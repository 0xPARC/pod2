# Backend types

On the backend, there is only a single type: `Value`.

A `Value` is simply a tuple of field elements.  With the plonky2 backend, a `Value` is a tuple of 4 field elements.  In general, the backend will expose a constant `VALUE_SIZE`, and a `Value` will be a tuple of `VALUE_SIZE` field elements.

## Integers and booleans

The backend encoding stores integers in such a way that arithmetic operations (addition, multiplication, comparison) are inexpensive to verify in-circuit.

In the case of the Plonky2 backend, an integer $x$ (an `i64`) is first interpreted as a `u64` via its two's complement representation, which is then decomposed as
$$x = x_0 + x_1 \cdot 2^{32}$$
with $0 \leq x_0, x_1 < 2^{32}$ and represented as
$$\texttt{map}\ \iota\ [x_0, x_1, 0, -1],$$
where $\iota:\mathbb{N}\cup\{0\}\rightarrow\texttt{GoldilocksField}$ is the canonical projection.

We use `-1` as a tag in the last limb in order to distinguish the encoding of 0 from an empty value with zeroes.  `-1` in the GoldilocksField has the canonical projection of `18446744069414584320 = 0xffffffff00000000`.

On the backend, a boolean is stored as an integer, either 0 or 1; so logical operations on booleans are also inexpensive.

## Hashing

Every hash POD2 computes belongs to a *domain*, and the Plonky2 backend uses one Poseidon
construction for all of them:

$$\texttt{hash}_d(x_0, \dots, x_{n-1}),$$

a Poseidon sponge (rate 8, capacity 4) in overwrite mode whose initial state has a zero rate and
the capacity $[\texttt{tag}(d), n, 0, 0]$. The input is absorbed 8 elements at a time, each
block overwriting the first elements of the rate followed by a permutation (an empty input
takes one permutation), and the hash is the first 4 elements of the rate.

The input never writes the capacity, so each pair (domain, input length) is a separate
function: a hash in one domain can't equal a hash in another, and an input can't collide with a
longer input that extends it. The domains and their tags are:

| tag | domain | input |
|-----|--------|-------|
| 1 | Merkle leaf | `key ‖ value` |
| 2 | Merkle intermediate node | `left ‖ right` |
| 3 | string (values and dictionary keys) | the packed bytes, below |
| 4 | public key | the point's `x ‖ u` coordinates |
| 5 | secret key | the scalar's 32-bit limbs |
| 6 | the `Hash` operation | `a ‖ b` |
| 7 | predicate | the predicate's field encoding |
| 8 | custom predicate | the predicate definition (its value in the batch's Merkle tree) |
| 9 | statement | the statement's field encoding |
| 10 | verifier data | a circuit's `circuit_digest ‖ constants_sigmas_cap` |
| 11, 12 | MainPOD circuit internals | custom predicate table entries, operation queries |

## Strings

The backend encoding stores strings as hashes.  For this reason, string operations (substrings, accessing individual characters) are hard to verify in-circuit.  The POD2 system does not provide methods for manipulating strings.

In other words: As POD2 sees it, two strings are either equal or not equal.  There are no other relationships between strings.

In the case of the Plonky2 backend, a string is converted to a sequence of bytes with the byte `0x01` appended as  padding, then the bytes are split into 7-byte chunks starting from the left, these chunks then being interpreted as integers in little-endian form, each of which is naturally an element of `GoldilocksField`, whence the resulting sequence is hashed in the string domain. Symbolically, given a string $s$, its hash is defined by

$$\texttt{hash}_\texttt{string}(\texttt{map}\ (\iota\circ\jmath_\texttt{le-bytes->int})\ \texttt{chunks}_7(\jmath_\texttt{string->bytes}(s)\ \texttt{++}\ [\texttt{0x01}])),$$

where $\texttt{hash}_\texttt{string}$ is the hash of the string domain (see [Hashing](#hashing)), $\iota$ is as above, $\texttt{chunks}_{n}:[\texttt{u8}]\rightarrow [[\texttt{u8}]]$ is defined such that[^aux]

$$\texttt{chunks}_n(v) = \textup{if}\ v = [\ ]\ \textup{then}\ [\ ]\ \textup{else}\ [\texttt{take}_n v]\ \texttt{++}\ \texttt{chunks}_n(\texttt{drop}_n v),$$

the mapping $\jmath_\texttt{le-bytes->int}: [u8] \rightarrow{N}\cup\{0\}$ is given by

$$[b_0,\dots,b_{N-1}]\mapsto \sum_{i=0}^{N-1} b_i \cdot 2^{8i},$$

and $\jmath_\texttt{string->bytes}$ is the canonical mapping of a string to its UTF-8 representation.

## Keys and predicates

A `PublicKey` (an elliptic curve point) and a `SecretKey` (a scalar) are
represented by the hash of their field element representation, each in its own domain.  A
`Predicate` is represented by the hash of the predicate in the predicate domain (see
[custom predicates](./customhash.md)).

## Compound types

The three front-end compound types (`Dictionary`, `Array`, `Set`) are all represented as Merkle roots on the backend.  The details of the representation are explained on a separate [Merkle tree](./merkletree.md) page.

[^aux]: Definitions of `drop` and `take` may be found [here](https://hackage.haskell.org/package/haskell98-2.0.0.3/docs/Prelude.html#v:drop) and [here](https://hackage.haskell.org/package/haskell98-2.0.0.3/docs/Prelude.html#v:take).
