/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Renshaw, Jason Reed, Adaptation to Verso by Emilio J. Gallego Arias
-/

import Macros
import Bibliography
import Cayley

open Verso.Genre
open Verso.Genre.Manual hiding citep citet citehere
open Informal

set_option doc.verso true
set_option verso.blueprint.trimTeXLabelPrefix true

#doc (Manual) "Cayley coordinates" =>

%%%
tag := "chap:cayley"
%%%

Angles make rotation matrices transcendental functions of the coordinates. Cayley
coordinates make them rational, so that every quantity in the case analysis becomes a
polynomial after clearing positive denominators.

```tex
Angles make rotation matrices transcendental functions of the coordinates. Cayley
coordinates make them rational, so that every quantity in the case analysis becomes a
polynomial after clearing positive denominators.
```

:::definition "def:cayley" (lean := "Cayley.cayleyDenom, Cayley.cayleyNumeratorMatrix, Cayley.cayleyMatrix")
For $`r = (x, y, z) \in \R^3` let $`D(r) = 1 + x^2 + y^2 + z^2` and

$$`
N(r) = \begin{pmatrix}
    1 + x^2 - y^2 - z^2 & 2(xy - z) & 2(xz + y) \\
    2(xy + z) & 1 - x^2 + y^2 - z^2 & 2(yz - x) \\
    2(xz - y) & 2(yz + x) & 1 - x^2 - y^2 + z^2
  \end{pmatrix}.
`

The *Cayley rotation* of $`r` is $`\mathrm{Cay}(r) = N(r) / D(r)`. It is the
rotation by the unit quaternion proportional to $`(1, x, y, z)`.
:::

```tex
\begin{definition}
\label{def:cayley}
\lean{Cayley.cayleyDenom, Cayley.cayleyNumeratorMatrix, Cayley.cayleyMatrix}
\leanok
For $r = (x, y, z) \in \R^3$ let $D(r) = 1 + x^2 + y^2 + z^2$ and
\[
  N(r) = \begin{pmatrix}
    1 + x^2 - y^2 - z^2 & 2(xy - z) & 2(xz + y) \\
    2(xy + z) & 1 - x^2 + y^2 - z^2 & 2(yz - x) \\
    2(xz - y) & 2(yz + x) & 1 - x^2 - y^2 + z^2
  \end{pmatrix}.
\]
The \emph{Cayley rotation} of $r$ is $\mathrm{Cay}(r) = N(r) / D(r)$. It is the
rotation by the unit quaternion proportional to $(1, x, y, z)$.
\end{definition}
```

The numerator $`N(r)` is a polynomial with integer coefficients, defined over any
commutative ring, and the denominator is positive.

```tex
The numerator $N(r)$ is a polynomial with integer coefficients, defined over any
commutative ring, and the denominator is positive.
```

Geometrically, if $`a` is a unit vector and $`-\pi < \theta < \pi`, then
$`r = \tan(\theta/2)\,a` gives the rotation through angle $`\theta` about $`a`.
In particular, $`r = 0` gives the identity, and small $`r` describes a small rotation.
A single Cayley chart misses rotations through angle $`\pi`; the chart bases in
{bpref "def:charts"}[] allow the reduction to cover each symmetry orbit
using bounded Cayley coordinates.

```tex
Geometrically, if $a$ is a unit vector and $-\pi < \theta < \pi$, then
$r = \tan(\theta/2)\,a$ gives the rotation through angle $\theta$ about $a$.
In particular, $r = 0$ gives the identity, and small $r$ describes a small rotation.
A single Cayley chart misses rotations through angle $\pi$; the chart bases in
Definition~\ref{def:charts} allow the reduction to cover each symmetry orbit
using bounded Cayley coordinates.
```

:::lemma_ "lem:cayley_so3" (lean := "Cayley.cayleyMatrix_mem_SO3, Cayley.cayleyDenom_pos") (uses := "def:cayley")
$`D(r) > 0` and $`\mathrm{Cay}(r) \in SO(3)` for every $`r \in \R^3`.
:::

```tex
\begin{lemma}
\label{lem:cayley_so3}
\lean{Cayley.cayleyMatrix_mem_SO3, Cayley.cayleyDenom_pos}
\leanok
\uses{def:cayley}
$D(r) > 0$ and $\mathrm{Cay}(r) \in SO(3)$ for every $r \in \R^3$.
\end{lemma}
```

:::proof "lem:cayley_so3"
Direct computation: $`N(r) N(r)^T = D(r)^2 I` and $`\det N(r) = D(r)^3`.
:::

```tex
\begin{proof}
\leanok
Direct computation: $N(r) N(r)^T = D(r)^2 I$ and $\det N(r) = D(r)^3$.
\end{proof}
```

:::lemma_ "lem:cayley_rodrigues" (lean := "Cayley.num_sub_denom") (uses := "def:cayley")
*Rodrigues form.* For every $`S \in \R^3`,

$$`
N(r) S - D(r) S = 2\,\bigl(r \times S + r \times (r \times S)\bigr).
`

Equivalently $`\mathrm{Cay}(r) S - S = \frac{2}{D(r)} \bigl(r \times S + r \times (r \times S)\bigr)`.
:::

```tex
\begin{lemma}[Rodrigues form]
\label{lem:cayley_rodrigues}
\lean{Cayley.num_sub_denom}
\leanok
\uses{def:cayley}
For every $S \in \R^3$,
\[
  N(r) S - D(r) S = 2\,\bigl(r \times S + r \times (r \times S)\bigr).
\]
Equivalently $\mathrm{Cay}(r) S - S = \frac{2}{D(r)} \bigl(r \times S + r \times (r \times S)\bigr)$.
\end{lemma}
```

:::proof "lem:cayley_rodrigues"
Expand $`N(r) S = (1 - |r|^2) S + 2 r (r \cdot S) + 2 r \times S` and use
$`r \times (r \times S) = r (r \cdot S) - |r|^2 S`.
:::

```tex
\begin{proof}
\leanok
Expand $N(r) S = (1 - |r|^2) S + 2 r (r \cdot S) + 2 r \times S$ and use
$r \times (r \times S) = r (r \cdot S) - |r|^2 S$.
\end{proof}
```

Substitute $`r=\rho c` in the Rodrigues formula. Both terms of
$`D(r)(\mathrm{Cay}(r) S - S)` contain a factor $`\rho`.
This gives the contact identity in {bpref "lem:paired"}[].

```tex
Substitute $r=\rho c$ in the Rodrigues formula. Both terms of
$D(r)(\mathrm{Cay}(r) S - S)$ contain a factor $\rho$.
This gives the contact identity in Lemma~\ref{lem:paired}.
```

:::lemma_ "lem:cayley_trace" (lean := "Cayley.trace_cayleyMatrix") (uses := "def:cayley")
$`\tr \mathrm{Cay}(r) = (3 - |r|^2) / (1 + |r|^2)`.
:::

```tex
\begin{lemma}
\label{lem:cayley_trace}
\lean{Cayley.trace_cayleyMatrix}
\leanok
\uses{def:cayley}
$\tr \mathrm{Cay}(r) = (3 - |r|^2) / (1 + |r|^2)$.
\end{lemma}
```

:::proof "lem:cayley_trace"
Direct computation.
:::

```tex
\begin{proof}
\leanok
Direct computation.
\end{proof}
```

:::theorem "thm:cayley_surj" (lean := "Cayley.exists_cayleyMatrix_of_trace") (uses := "lem:cayley_so3")
Every $`A \in SO(3)` with $`1+\tr A>0` is $`\mathrm{Cay}(r)` for some $`r`.
:::

```tex
\begin{theorem}
\label{thm:cayley_surj}
\lean{Cayley.exists_cayleyMatrix_of_trace}
\leanok
\uses{lem:cayley_so3}
Every $A \in SO(3)$ with $1+\tr A>0$ is $\mathrm{Cay}(r)$ for some $r$.
\end{theorem}
```

:::proof "thm:cayley_surj"
Let $`d = 1 + \tr A > 0` and let $`r = (A_{21} - A_{12},\ A_{02} - A_{20},\ A_{10} - A_{01}) / d`
be the skew part of $`A` divided by $`d`. (In terms of the unit quaternion $`(q_0, q)` of $`A`,
$`d = 4 q_0^2` and $`r = q / q_0`.) A rotation satisfies $`A A^T = A^T A = I` and is its own
cofactor matrix. These quadratic relations give, by linear combination,

$$`
r_0^2 = \frac{1 + A_{00} - A_{11} - A_{22}}{d}, \qquad
r_0 r_1 = \frac{A_{01} + A_{10}}{d},
`

and the four similar identities for the other squares and products. Hence
$`|r|^2 = (3 - \tr A)/d` and $`D(r) = 4/d`, and substituting the six identities into
the entries of $`N(r)/D(r)` gives $`A`.
:::

```tex
\begin{proof}
\leanok
Let $d = 1 + \tr A > 0$ and let $r = (A_{21} - A_{12},\ A_{02} - A_{20},\ A_{10} - A_{01}) / d$
be the skew part of $A$ divided by $d$. (In terms of the unit quaternion $(q_0, q)$ of $A$,
$d = 4 q_0^2$ and $r = q / q_0$.) A rotation satisfies $A A^T = A^T A = I$ and is its own
cofactor matrix. These quadratic relations give, by linear combination,
\[
  r_0^2 = \frac{1 + A_{00} - A_{11} - A_{22}}{d}, \qquad
  r_0 r_1 = \frac{A_{01} + A_{10}}{d},
\]
and the four similar identities for the other squares and products. Hence
$|r|^2 = (3 - \tr A)/d$ and $D(r) = 4/d$, and substituting the six identities into
the entries of $N(r)/D(r)$ gives $A$.
\end{proof}
```

# Projective views

:::definition "def:view" (lean := "Cayley.Projective.view")
For $`(u,v)\in [0,1]^2` put

$$`
n(u,v)=(u,\tfrac{57}{128}uv,1-u).
`

The screen in object coordinates is the plane perpendicular to $`n(u,v)`.
:::

```tex
\begin{definition}
\label{def:view}
\lean{Cayley.Projective.view}
\leanok
For $(u,v)\in [0,1]^2$ put
\[
 n(u,v)=(u,\tfrac{57}{128}uv,1-u).
\]
The screen in object coordinates is the plane perpendicular to $n(u,v)$.
\end{definition}
```

:::lemma_ "lem:outer_view" (lean := "Cayley.Projective.view_square") (uses := "def:view")
Every unit vector $`(x,y,z)` with $`x,z\ge 0` and $`0\le y\le 57x/128`
is a positive multiple of $`n(u,v)` for some $`(u,v)\in [0,1]^2`.
:::

```tex
\begin{lemma}
\label{lem:outer_view}
\lean{Cayley.Projective.view_square}
\leanok
\uses{def:view}
Every unit vector $(x,y,z)$ with $x,z\ge 0$ and $0\le y\le 57x/128$
is a positive multiple of $n(u,v)$ for some $(u,v)\in [0,1]^2$.
\end{lemma}
```

:::proof "lem:outer_view"
If $`x+z=0` then all three coordinates vanish. Thus $`x+z>0`.
Intersect the ray with the plane $`x+z=1` by setting $`u=x/(x+z)`.
For $`x>0` take $`v=128y/(57x)`. At the pole $`x=0` any $`v` works.
Then $`(x,y,z)=(x+z)n(u,v)`.
:::

```tex
\begin{proof}
\leanok
If $x+z=0$ then all three coordinates vanish. Thus $x+z>0$.
Intersect the ray with the plane $x+z=1$ by setting $u=x/(x+z)$.
For $x>0$ take $v=128y/(57x)$. At the pole $x=0$ any $v$ works.
Then $(x,y,z)=(x+z)n(u,v)$.
\end{proof}
```
