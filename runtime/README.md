# Runtime

Runtime for logical APIs covering memory management,
streams, files, sockets, threads, synchronization and heterogeneous devices.
Contracts and abstract operational models will be defined inside the logic. Native,
simulated, deterministic testing, recording/replay, remote and lower-level-API
implementations may share a contract when their conformance evidence justifies it.

Implementations must be classified as verified, isolated/enforced or explicitly
assumed conformant. Specifications alone do not establish runtime correctness.
See the [logical API design](../docs/logical-apis.md).

The [first ABI](gnosis.h) supports heap allocation, RNG and stdout
for the [random sum example](../docs/random-list.md). The
[native adapter](platforms/posix/services.c) uses malloc, free,
`/dev/urandom` and writes to descriptor 1. The
[scripted adapter](testing/scripted.c) checks cell contents, release
order and resource counts, and injects failures. Both are unverified.
Run `make test-random-sum` at the repository root.

As implementations arrive, use `common/` for shared runtime machinery,
`platforms/` for operating-system backends and `testing/` for simulated or
deterministic implementations. Introduce each directory when it has content.
Logical API specifications and bindings belong in `libraries/`; concrete
runtime implementations and their refinement evidence belong here.
