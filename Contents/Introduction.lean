/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Renshaw, Jason Reed, Adaptation to Verso by Emilio J. Gallego Arias
-/

import Macros
import Bibliography

open Verso.Genre
open Verso.Genre.Manual hiding citep citet citehere
open Informal

set_option doc.verso true
set_option verso.blueprint.trimTeXLabelPrefix true

#doc (Manual) "Introduction" =>

{citet polyhedron.without.rupert}[] constructed a convex
polyhedron, the *Noperthedron*, and proved that it does not have Rupert's
property: no copy of it can be passed through a hole in another copy. This blueprint
describes a Lean proof of the same theorem that is checked by the Lean kernel alone,
using only the standard axioms.

```tex
Steininger and Yurkevich~\cite{polyhedron.without.rupert} constructed a convex
polyhedron, the \emph{Noperthedron}, and proved that it does not have Rupert's
property: no copy of it can be passed through a hole in another copy. This blueprint
describes a Lean proof of the same theorem that is checked by the Lean kernel alone,
using only the standard axioms.
```

The overall strategy agrees with {citet polyhedron.without.rupert}[]: reduce to purely
rotational passages, use the symmetries of the Noperthedron to shrink the space of
rotation pairs to a bounded box, cover that box by a large tree of sub-boxes, and
exclude each sub-box using the domain constraints or by exhibiting an inner point
whose shadow cannot lie strictly inside the outer shadow. The details differ in several ways.

```tex
The overall strategy agrees with~\cite{polyhedron.without.rupert}: reduce to purely
rotational passages, use the symmetries of the Noperthedron to shrink the space of
rotation pairs to a bounded box, cover that box by a large tree of sub-boxes, and
exclude each sub-box using the domain constraints or by exhibiting an inner point
whose shadow cannot lie strictly inside the outer shadow. The details differ in several ways.
```

- **Projective views.** A ray describes the outer view. Only the relative
     rotation needs Cayley coordinates (Chapter {ref "chap:cayley"}[Cayley coordinates]).
     Two fixed normals on opposite sides of the screen give a separating direction
     that varies with the view (Chapter {ref "chap:certificates"}[Boxes and leaf certificates]).
- **A different reduction.** The symmetry reduction
     (Chapter {ref "chap:reduction"}[The reduction]) puts the outer view in a wedge.
     A quaternion score chooses one of two charts and a representative of
     the relative rotation in its symmetry orbit at the same time.
- **No local theorem.** Near the configurations where the inner and outer
     shadows coincide, {citet polyhedron.without.rupert}[] uses a separate local argument.
     We blow up these configurations (Section {ref "sec:blowup"}[Blowing up the alignments]) and bound the
     error in the support gap by a multiple of the radius.
- **Bounds on boxes.** The support gap is quadratic in lifted rotation
     coordinates. We check its bilinear form on every pair of lifted corners
     (Chapter {ref "chap:polybounds"}[Quadratic forms on a box]).
     The symmetry test minimizes over rotations at each viewing corner.
     Chapter {ref "chap:data"}[Irrational data] controls the errors in the fixed tables.

```tex
\begin{itemize}
\item \textbf{Projective views.} A ray describes the outer view. Only the relative
  rotation needs Cayley coordinates (Chapter~\ref{chap:cayley}).
  Two fixed normals on opposite sides of the screen give a separating direction
  that varies with the view (Chapter~\ref{chap:certificates}).
\item \textbf{A different reduction.} The symmetry reduction
  (Chapter~\ref{chap:reduction}) puts the outer view in a wedge.
  A quaternion score chooses one of two charts and a representative of
  the relative rotation in its symmetry orbit at the same time.
\item \textbf{No local theorem.} Near the configurations where the inner and outer
  shadows coincide, \cite{polyhedron.without.rupert} uses a separate local argument.
  We blow up these configurations (Section~\ref{sec:blowup}) and bound the
  error in the support gap by a multiple of the radius.
\item \textbf{Bounds on boxes.} The support gap is quadratic in lifted rotation
  coordinates. We check its bilinear form on every pair of lifted corners
  (Chapter~\ref{chap:polybounds}).
  The symmetry test minimizes over rotations at each viewing corner.
  Chapter~\ref{chap:data} controls the errors in the fixed tables.
\end{itemize}
```

The case analysis uses 12 trees. Lean finds the trees by floating-point search
during elaboration and checks them by exact arithmetic in the kernel
(Chapter {ref "chap:main"}[The case analysis and the main theorem]).

```tex
The case analysis uses 12 trees. Lean finds the trees by floating-point search
during elaboration and checks them by exact arithmetic in the kernel
(Chapter~\ref{chap:main}).
```
