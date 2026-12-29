# Runtime

`make linux-runtime` produces `build/libgnosis-linux.a` for the
[Linux stream program](../docs/stream-copy.md). The single-threaded
[stream ABI](streams.h) uses fresh buffer tokens and validates the
readable range at each write. Run `make test-streams` to exercise
allocation, bounds, stale tokens and partial reads. The write
interceptor under `testing/` is linked only into fault tests.

Runtime for logical APIs covering memory management,
streams, files, sockets, threads, synchronization and heterogeneous devices.
Contracts and abstract operational models will be defined inside the logic. Native,
simulated, deterministic testing, recording/replay, remote and lower-level-API
implementations may share a contract when their conformance evidence justifies it.

Implementations must be classified as verified, isolated/enforced or explicitly
assumed conformant. Specifications alone do not establish runtime correctness.
See the [logical API design](../docs/logical-apis.md).

The [service ABI](gnosis.h) supports heap allocation, RNG and stdout.
The [native adapter](platforms/posix/services.c) uses malloc, free,
`/dev/urandom` and writes to descriptor 1. Its conformance and that of
the stream adapter remain assumptions.

As implementations arrive, use `common/` for shared runtime machinery,
`platforms/` for operating-system backends and `testing/` for simulated or
deterministic implementations. Introduce each directory when it has content.
Logical API specifications and bindings belong in `libraries/`; concrete
runtime implementations and their refinement evidence belong here.
