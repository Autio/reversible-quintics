# What we used from Alex Gerko’s proof

The bound of four for quadratic fields comes from [Alex Gerko’s formal proof of the quadratic bound](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71).
The `band_cycle`, `three_near` and `fourth_dips` proofs in [Witness.lean](Witness.lean) adapt parts of the arguments in
[StarCycles.lean](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/StarCycles.lean),
[Shi.lean](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/Shi.lean) and
[FourLower.lean](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/FourLower.lean).
We kept track of the coordinates of the cycles because we needed to know which side of a moving line they lie on.
[LocalIsolation.lean](LocalIsolation.lean) builds on Gerko’s construction of return sections.
[Nests.lean](Nests.lean) uses `Conjugacy.surrounds_map`, `disk_marks`, and `nest_alternatives` from the same upstream revision. Gerko’s material remains under the 0BSD terms below. The [project license](LICENSE) applies to our original contributions.

## Gerko’s [0BSD notice](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/LICENSE)

Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
