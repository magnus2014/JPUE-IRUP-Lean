# Representative certificates

The current integrated certificates are in [../lean/PubLean05Representatives.lean](../lean/PubLean05Representatives.lean).
Eight declarations certify the uniform fractional optimum, a vertex, full rank,
the integer lower bound, a feasible integer solution of cost one more, and the canonical row sets:

- `certificate_P4`
- `certificate_P6`
- `certificate_P6dual`
- `certificate_C1` through `certificate_C5`

The passage of these rational certificates to real vertices and real optima is
`PubLean05.representative_real` in `../lean/PubLean05Final.lean`.
The historical independent finite certificate file `PubSynth01.lean` is retained
only as a supplementary computational check. The integrated theorem does not
depend on it.
