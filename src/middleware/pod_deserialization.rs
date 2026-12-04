use std::{
    collections::HashMap,
    sync::{LazyLock, Mutex},
};

use crate::middleware::{BackendError, Params, Pod, PodType, Result, VDSet};

type DeserializeFn = fn(
    params: Params,
    data: serde_json::Value,
    vd_set: VDSet,
) -> Result<Box<dyn Pod>, BackendError>;

static DESERIALIZERS: LazyLock<Mutex<HashMap<usize, DeserializeFn>>> =
    LazyLock::new(backend::deserializers_default);

pub fn register_pod_deserializer(pod_type: usize, deserialize_fn: DeserializeFn) {
    DESERIALIZERS
        .lock()
        .unwrap()
        .insert(pod_type, deserialize_fn);
}

#[cfg(any(test, feature = "mock"))]
pub fn register_mock_deserializers() {
    backend::deserializers_mock()
        .into_iter()
        .for_each(|(pod_type, deserialize_fn)| register_pod_deserializer(pod_type, deserialize_fn));
}

pub fn deserialize_pod(
    pod_type: usize,
    params: Params,
    vd_set: VDSet,
    data: serde_json::Value,
) -> Result<Box<dyn Pod>, BackendError> {
    let deserialize_fn: DeserializeFn =
        *DESERIALIZERS
            .lock()
            .unwrap()
            .get(&pod_type)
            .ok_or(BackendError::custom(format!(
                "pod deserializer for pod_type={} not registered.  See https://github.com/0xPARC/pod2/wiki/PodType for pod type assignments.",
                pod_type
            )))?;

    deserialize_fn(params, data, vd_set)
}

#[cfg(feature = "backend_plonky2")]
mod backend {
    use super::*;
    #[cfg(any(test, feature = "mock"))]
    use crate::backends::plonky2::mock::{emptypod::MockEmptyPod, mainpod::MockMainPod};
    use crate::backends::plonky2::{emptypod::EmptyPod, mainpod::MainPod};

    fn deserialize_data<P: Pod>(
        params: Params,
        data: serde_json::Value,
        vd_set: VDSet,
    ) -> Result<Box<dyn Pod>, BackendError> {
        Ok(Box::new(P::deserialize_data(params, data, vd_set)?))
    }

    pub(super) fn deserializers_default() -> Mutex<HashMap<usize, DeserializeFn>> {
        let mut map: HashMap<usize, DeserializeFn> = HashMap::new();
        map.insert(PodType::Empty as usize, deserialize_data::<EmptyPod>);
        map.insert(PodType::Main as usize, deserialize_data::<MainPod>);
        Mutex::new(map)
    }

    #[cfg(any(test, feature = "mock"))]
    pub(super) fn deserializers_mock() -> HashMap<usize, DeserializeFn> {
        let mut map: HashMap<usize, DeserializeFn> = HashMap::new();
        map.insert(
            PodType::MockEmpty as usize,
            deserialize_data::<MockEmptyPod>,
        );
        map.insert(PodType::MockMain as usize, deserialize_data::<MockMainPod>);
        map
    }
}
