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

#doc (Manual) "The reduction" =>

%%%
tag := "chap:reduction"
%%%

This chapter shows that if $`\PPP` is Rupert, then there is a Rupert pair of a special
form, with coordinates in a bounded set.

```tex
This chapter shows that if $\PPP$ is Rupert, then there is a Rupert pair of a special
form, with coordinates in a bounded set.
```

{bpref "lem:exists_rup_pair"}[] has already removed the translation,
leaving two rotations with three parameters each. Rotating both shadows together
in the screen preserves containment, so one of these six parameters is redundant.
We use two parameters for the outer viewing direction and three for the relative
rotation of the inner copy. We keep the outer rotation $`R_o` and record only

```tex
Lemma~\ref{lem:exists_rup_pair} has already removed the translation,
leaving two rotations with three parameters each. Rotating both shadows together
in the screen preserves containment, so one of these six parameters is redundant.
We use two parameters for the outer viewing direction and three for the relative
rotation of the inner copy. We keep the outer rotation $R_o$ and record only
```

$$`
R_o^T e_z = d\,n(u,v), \qquad R_i = R_o B_j \mathrm{Cay}(r), \qquad d>0.
`

```tex
\[
  R_o^T e_z = d\,n(u,v), \qquad R_i = R_o B_j \mathrm{Cay}(r), \qquad d>0.
\]
```

Here $`(u,v)` specifies the outer view ({bpref "lem:outer_view"}[]),
$`r=(r_0,r_1,r_2)` specifies the relative rotation within a chart, and
$`j\in\{0,1\}` is the chart label ({bpref "def:charts"}[]).
The symmetries and chart choices below restrict these five coordinates to a bounded
domain while preserving a representative of every possible Rupert pair. Coordinates
need not be unique on chart boundaries or at ties in the symmetry reduction.

```tex
Here $(u,v)$ specifies the outer view (Lemma~\ref{lem:outer_view}),
$r=(r_0,r_1,r_2)$ specifies the relative rotation within a chart, and
$j\in\{0,1\}$ is the chart label (Definition~\ref{def:charts}).
The symmetries and chart choices below restrict these five coordinates to a bounded
domain while preserving a representative of every possible Rupert pair. Coordinates
need not be unique on chart boundaries or at ties in the symmetry reduction.
```

Throughout,
$`g_k = R_z(2\pi k/15)` for $`k = 0, \dots, 14`; these are the rotations in
$`\mathcal{C}_{30}`, and $`\PPP = -\PPP`.

```tex
Throughout,
$g_k = R_z(2\pi k/15)$ for $k = 0, \dots, 14$; these are the rotations in
$\mathcal{C}_{30}$, and $\PPP = -\PPP$.
```

# Moves that preserve Rupert pairs

:::lemma_ "lem:move_left" (lean := "Cayley.rupPair_left, Cayley.rupPair_RxPi") (uses := "def:shadow")
*Common left factor.* Let $`L` be an orthogonal $`3 \times 3` matrix whose third row is $`\pm e_z`. If
$`(R_o, R_i)` is a Rupert pair, then so is $`(L R_o, L R_i)`. In particular this holds for
the half-turn $`L = R_x(\pi) = \mathrm{diag}(1, -1, -1)`.
:::

```tex
\begin{lemma}[Common left factor]
\label{lem:move_left}
\lean{Cayley.rupPair_left, Cayley.rupPair_RxPi}
\leanok
\uses{def:shadow}
Let $L$ be an orthogonal $3 \times 3$ matrix whose third row is $\pm e_z$. If
$(R_o, R_i)$ is a Rupert pair, then so is $(L R_o, L R_i)$. In particular this holds for
the half-turn $L = R_x(\pi) = \mathrm{diag}(1, -1, -1)$.
\end{lemma}
```

:::proof "lem:move_left"
The third column of $`L` is $`\pm e_z` as well, so $`L` is block diagonal and its upper left
$`2 \times 2` block $`\ell` is orthogonal. Then $`\pi \circ L = \ell \circ \pi`, so
$`\mathrm{Sh}(L R) = \ell(\mathrm{Sh}(R))`, and $`\ell` is a homeomorphism of the screen.
:::

```tex
\begin{proof}
\leanok
The third column of $L$ is $\pm e_z$ as well, so $L$ is block diagonal and its upper left
$2 \times 2$ block $\ell$ is orthogonal. Then $\pi \circ L = \ell \circ \pi$, so
$\mathrm{Sh}(L R) = \ell(\mathrm{Sh}(R))$, and $\ell$ is a homeomorphism of the screen.
\end{proof}
```

:::lemma_ "lem:move_sym" (lean := "Cayley.rupPair_inner_gR, Cayley.rupPair_outer_gR, Cayley.shadow_mul_gR") (uses := "def:shadow, def:noperthedron")
*Symmetries.* If $`(R_o, R_i)` is a Rupert pair, then so are $`(R_o g_k, R_i)` and $`(R_o, R_i g_k)`.
:::

```tex
\begin{lemma}[Symmetries]
\label{lem:move_sym}
\lean{Cayley.rupPair_inner_gR, Cayley.rupPair_outer_gR, Cayley.shadow_mul_gR}
\leanok
\uses{def:shadow, def:noperthedron}
If $(R_o, R_i)$ is a Rupert pair, then so are $(R_o g_k, R_i)$ and $(R_o, R_i g_k)$.
\end{lemma}
```

:::proof "lem:move_sym"
$`g_k` permutes the vertices of $`\PPP`, so $`g_k \PPP = \PPP` and
$`\mathrm{Sh}(R g_k) = \mathrm{Sh}(R)`.
:::

```tex
\begin{proof}
\leanok
$g_k$ permutes the vertices of $\PPP$, so $g_k \PPP = \PPP$ and
$\mathrm{Sh}(R g_k) = \mathrm{Sh}(R)$.
\end{proof}
```

:::lemma_ "lem:move_halfturn" (lean := "Cayley.rupPair_inner_ZR, Cayley.shadow_ZR_mul") (uses := "def:shadow, lemma:nopert_point_symmetric")
*Inner half-turn.* If $`(R_o, R_i)` is a Rupert pair, then so is $`(R_o, R_z(\pi) R_i)`.
:::

```tex
\begin{lemma}[Inner half-turn]
\label{lem:move_halfturn}
\lean{Cayley.rupPair_inner_ZR, Cayley.shadow_ZR_mul}
\leanok
\uses{def:shadow, lemma:nopert_point_symmetric}
If $(R_o, R_i)$ is a Rupert pair, then so is $(R_o, R_z(\pi) R_i)$.
\end{lemma}
```

:::proof "lem:move_halfturn"
$`R_z(\pi)` negates the screen and $`\PPP = -\PPP`, so
$`\mathrm{Sh}(R_z(\pi) R) = -\mathrm{Sh}(R) = \mathrm{Sh}(R)`.
:::

```tex
\begin{proof}
\leanok
$R_z(\pi)$ negates the screen and $\PPP = -\PPP$, so
$\mathrm{Sh}(R_z(\pi) R) = -\mathrm{Sh}(R) = \mathrm{Sh}(R)$.
\end{proof}
```

# Step A: the outer view

:::lemma_ "lem:step_outer" (lean := "Cayley.step_flip, Cayley.step_azimuth, Cayley.step_wedge") (uses := "lem:move_left, lem:move_sym, lem:outer_view, lem:sin_wedge")
If there is a Rupert pair in $`SO(3)`, then there is one with
$`R_o^T e_z=d\,n(u,v)` for some $`d>0` and $`u,v\in[0,1]`.
:::

```tex
\begin{lemma}
\label{lem:step_outer}
\lean{Cayley.step_flip, Cayley.step_azimuth, Cayley.step_wedge}
\leanok
\uses{lem:move_left, lem:move_sym, lem:outer_view, lem:sin_wedge}
If there is a Rupert pair in $SO(3)$, then there is one with
$R_o^T e_z=d\,n(u,v)$ for some $d>0$ and $u,v\in[0,1]$.
\end{lemma}
```

:::proof "lem:step_outer"
Let $`n` be the view (third row) of $`R_o`. Applying $`R_x(\pi)` on the left if necessary
({bpref "lem:move_left"}[]) makes $`n_z \ge 0`.
Let $`(x_k,y_k)` be the first two coordinates of the view of $`R_o g_k`, and
write $`\theta=2\pi/15`. Choose $`k` maximizing $`x_k+x_{k+1}` among the 15
adjacent pairs of symmetry rays. Comparing with the previous pair gives
$`x_{k+1}\ge x_{k-1}`, and comparing with the next gives $`x_k\ge x_{k+2}`.
Since $`x_{k+1}-x_{k-1}=2\sin(\theta)\,y_k`, we have $`y_k\ge0` and
$`y_{k+1}\le0`. Thus

$$`
0\le y_k\cos\theta\le x_k\sin\theta.
`

This gives $`x_k\ge0` and $`y_k\le\tfrac{57}{128}x_k`
({bpref "lem:sin_wedge"}[]), including at the pole.
By {bpref "lem:move_sym"}[] we may replace $`R_o` by $`R_o g_k`. Apply
{bpref "lem:outer_view"}[] to the resulting third row.
:::

```tex
\begin{proof}
\leanok
Let $n$ be the view (third row) of $R_o$. Applying $R_x(\pi)$ on the left if necessary
(Lemma~\ref{lem:move_left}) makes $n_z \ge 0$.
Let $(x_k,y_k)$ be the first two coordinates of the view of $R_o g_k$, and
write $\theta=2\pi/15$. Choose $k$ maximizing $x_k+x_{k+1}$ among the 15
adjacent pairs of symmetry rays. Comparing with the previous pair gives
$x_{k+1}\ge x_{k-1}$, and comparing with the next gives $x_k\ge x_{k+2}$.
Since $x_{k+1}-x_{k-1}=2\sin(\theta)\,y_k$, we have $y_k\ge0$ and
$y_{k+1}\le0$. Thus
\[
  0\le y_k\cos\theta\le x_k\sin\theta.
\]
This gives $x_k\ge0$ and $y_k\le\tfrac{57}{128}x_k$
(Lemma~\ref{lem:sin_wedge}), including at the pole.
By Lemma~\ref{lem:move_sym} we may replace $R_o$ by $R_o g_k$. Apply
Lemma~\ref{lem:outer_view} to the resulting third row.
\end{proof}
```

# Step B: the relative rotation

:::lemma_ "lem:turn" (lean := "Cayley.Projective.turn, Cayley.Projective.turn_eq") (uses := "def:view")
For $`s\in SO(3)` with $`s^T e_z=d\,n`, where $`n=n(u,v)`, the half-turn about
the viewing ray is

$$`
H(n)=s^T R_z(\pi)s=\frac{2nn^T-(n\cdot n)I}{n\cdot n}.
`
:::

```tex
\begin{lemma}
\label{lem:turn}
\lean{Cayley.Projective.turn, Cayley.Projective.turn_eq}
\leanok
\uses{def:view}
For $s\in SO(3)$ with $s^T e_z=d\,n$, where $n=n(u,v)$, the half-turn about
the viewing ray is
\[
 H(n)=s^T R_z(\pi)s=\frac{2nn^T-(n\cdot n)I}{n\cdot n}.
\]
\end{lemma}
```

:::proof "lem:turn"
Conjugate $`R_z(\pi)=2e_z e_z^T-I` by $`s` and use $`d^2(n\cdot n)=1`.
:::

```tex
\begin{proof}
\leanok
Conjugate $R_z(\pi)=2e_z e_z^T-I$ by $s$ and use $d^2(n\cdot n)=1$.
\end{proof}
```

Fix the resulting outer rotation $`s=R_o` and write the inner rotation as $`s\,Q`, so that
$`Q = s^T R_i` is the *relative rotation*. The moves of {bpref "lem:move_sym"}[]
(inner) and {bpref "lem:move_halfturn"}[] act on $`Q` without changing $`s`:
$`Q \mapsto Q g_k` and $`Q \mapsto H Q`, where $`H = s^T R_z(\pi) s` is the half-turn about
the view. The orbit $`\{ H^e Q g_k : e \in \{0, 1\},\ 0 \le k < 15 \}` has at most 30
elements.

```tex
Fix the resulting outer rotation $s=R_o$ and write the inner rotation as $s\,Q$, so that
$Q = s^T R_i$ is the \emph{relative rotation}. The moves of Lemma~\ref{lem:move_sym}
(inner) and Lemma~\ref{lem:move_halfturn} act on $Q$ without changing $s$:
$Q \mapsto Q g_k$ and $Q \mapsto H Q$, where $H = s^T R_z(\pi) s$ is the half-turn about
the view. The orbit $\{ H^e Q g_k : e \in \{0, 1\},\ 0 \le k < 15 \}$ has at most 30
elements.
```

The poses that are hardest to exclude are the *aligned* ones, where the inner
and outer shadows coincide. The obvious ones have $`Q = I`. A second family comes from the
following rotation, which is not a symmetry of $`\PPP`.

```tex
The poses that are hardest to exclude are the \emph{aligned} ones, where the inner
and outer shadows coincide. The obvious ones have $Q = I$. A second family comes from the
following rotation, which is not a symmetry of $\PPP$.
```

:::definition "def:tau" (lean := "Cayley.tauR")
Let $`(x, y)` be the first two coordinates of $`C_3`. The matrix

$$`
\tau = \begin{pmatrix}
    -\frac{x^2 - y^2}{x^2 + y^2} & -\frac{2xy}{x^2 + y^2} & 0 \\
    -\frac{2xy}{x^2 + y^2} & \frac{x^2 - y^2}{x^2 + y^2} & 0 \\
    0 & 0 & -1
  \end{pmatrix}
`

is minus the reflection in the vertical plane through $`C_3`; it is a half-turn about a
horizontal axis, and it has rational entries.
:::

```tex
\begin{definition}
\label{def:tau}
\lean{Cayley.tauR}
\leanok
Let $(x, y)$ be the first two coordinates of $C_3$. The matrix
\[
  \tau = \begin{pmatrix}
    -\frac{x^2 - y^2}{x^2 + y^2} & -\frac{2xy}{x^2 + y^2} & 0 \\
    -\frac{2xy}{x^2 + y^2} & \frac{x^2 - y^2}{x^2 + y^2} & 0 \\
    0 & 0 & -1
  \end{pmatrix}
\]
is minus the reflection in the vertical plane through $C_3$; it is a half-turn about a
horizontal axis, and it has rational entries.
\end{definition}
```

:::lemma_ "lem:tau_pair" (lean := "Cayley.tauPair, Cayley.tau_pair") (uses := "def:tau, def:noperthedron")
For a vertex $`S = (-1)^\ell R_z(2\pi k/15)\, C_3` let
$`\sigma(S) = (-1)^{1-\ell} R_z(-2\pi k/15)\, C_3`. Then $`\tau S = \sigma(S)`.
:::

```tex
\begin{lemma}
\label{lem:tau_pair}
\lean{Cayley.tauPair, Cayley.tau_pair}
\leanok
\uses{def:tau, def:noperthedron}
For a vertex $S = (-1)^\ell R_z(2\pi k/15)\, C_3$ let
$\sigma(S) = (-1)^{1-\ell} R_z(-2\pi k/15)\, C_3$. Then $\tau S = \sigma(S)$.
\end{lemma}
```

:::proof "lem:tau_pair"
Use $`\tau R_z(\alpha) = R_z(-\alpha) \tau` and $`\tau C_3 = -C_3`.
:::

```tex
\begin{proof}
\leanok
Use $\tau R_z(\alpha) = R_z(-\alpha) \tau$ and $\tau C_3 = -C_3$.
\end{proof}
```

Since $`\sigma` is a bijection of the 30 points $`\mathcal{C}_{30} \cdot C_3`, the rotation
$`\tau` maps these points onto themselves.

```tex
Since $\sigma$ is a bijection of the 30 points $\mathcal{C}_{30} \cdot C_3$, the rotation
$\tau$ maps these points onto themselves.
```

The view straight down the $`z`-axis shows only the copies of $`C_3` on the boundary of
the shadow, and so do nearby views. For such views the pose with $`Q = \tau` is
therefore aligned, even though $`\tau \PPP \ne \PPP`. To handle both families, choose the
representative of the orbit that is closest to $`I` or to $`\tau`.

```tex
The view straight down the $z$-axis shows only the copies of $C_3$ on the boundary of
the shadow, and so do nearby views. For such views the pose with $Q = \tau$ is
therefore aligned, even though $\tau \PPP \ne \PPP$. To handle both families, choose the
representative of the orbit that is closest to $I$ or to $\tau$.
```

:::definition "def:orbit_score" (lean := "Cayley.Projective.score, Cayley.Projective.best") (uses := "def:tau")
Put $`B_0=I`, $`B_1=\tau`. Let $`x,y` be as in {bpref "def:tau"}[] and
$`A_0=(1,0,0,0)`, $`A_1=(0,-y,x,0)` be quaternions representing these rotations.
The *orbit score* is

$$`
F(X)=\max_{j=0,1}\|A_j\|^2(1+\tr(B_j^T X)).
`
:::

```tex
\begin{definition}
\label{def:orbit_score}
\lean{Cayley.Projective.score, Cayley.Projective.best}
\leanok
\uses{def:tau}
Put $B_0=I$, $B_1=\tau$. Let $x,y$ be as in Definition~\ref{def:tau} and
$A_0=(1,0,0,0)$, $A_1=(0,-y,x,0)$ be quaternions representing these rotations.
The \emph{orbit score} is
\[
 F(X)=\max_{j=0,1}\|A_j\|^2(1+\tr(B_j^T X)).
\]
\end{definition}
```

Here $`\kappa=\|A_1\|^2=x^2+y^2` is slightly below one.
The Lean implementation scales both $`A_j` by $`10^{10}` to use integer
coordinates, multiplying all scores by the same positive constant.

```tex
Here $\kappa=\|A_1\|^2=x^2+y^2$ is slightly below one.
The Lean implementation scales both $A_j$ by $10^{10}$ to use integer
coordinates, multiplying all scores by the same positive constant.
```

:::lemma_ "lem:step_orbit" (lean := "Cayley.step_orbit_for") (uses := "lem:move_sym, lem:move_halfturn, lem:turn, def:orbit_score")
If $`(s, R_i)` is a Rupert pair with $`R_i \in SO(3)`, then there is a Rupert pair
$`(s, s\,Q)` with $`Q \in SO(3)` and $`F(H^e Q g_k) \le F(Q)` for all $`e` and $`k`.
:::

```tex
\begin{lemma}
\label{lem:step_orbit}
\lean{Cayley.step_orbit_for}
\leanok
\uses{lem:move_sym, lem:move_halfturn, lem:turn, def:orbit_score}
If $(s, R_i)$ is a Rupert pair with $R_i \in SO(3)$, then there is a Rupert pair
$(s, s\,Q)$ with $Q \in SO(3)$ and $F(H^e Q g_k) \le F(Q)$ for all $e$ and $k$.
\end{lemma}
```

:::proof "lem:step_orbit"
Take the element of the finite orbit of $`s^T R_i` with the largest score; it is reached
by the moves of {bpref "lem:move_sym"}[] and {bpref "lem:move_halfturn"}[], and the orbit of
a member of the orbit is the same orbit.
:::

```tex
\begin{proof}
\leanok
Take the element of the finite orbit of $s^T R_i$ with the largest score; it is reached
by the moves of Lemmas~\ref{lem:move_sym} and~\ref{lem:move_halfturn}, and the orbit of
a member of the orbit is the same orbit.
\end{proof}
```

# Two alignment charts

:::definition "def:charts" (lean := "Cayley.chartB, Cayley.Qm, Cayley.Projective.pose, Cayley.Projective.axial, Cayley.Projective.ray") (uses := "def:orbit_score, lem:turn")
Write $`Q_j(r)=B_j\mathrm{Cay}(r)` and $`q_j(r)=A_j(1,r)`.
Let $`G_k=(\cos(k\theta_1),0,0,\sin(k\theta_1))` for $`\theta_1=2\pi/15`.
These quaternions represent $`g_{2k}`, which run through all axial symmetries.
Let $`N_0=1` and $`N_1=(0,n)` represent the identity and the viewing half-turn.
:::

```tex
\begin{definition}
\label{def:charts}
\lean{Cayley.chartB, Cayley.Qm, Cayley.Projective.pose, Cayley.Projective.axial, Cayley.Projective.ray}
\leanok
\uses{def:orbit_score, lem:turn}
Write $Q_j(r)=B_j\mathrm{Cay}(r)$ and $q_j(r)=A_j(1,r)$.
Let $G_k=(\cos(k\theta_1),0,0,\sin(k\theta_1))$ for $\theta_1=2\pi/15$.
These quaternions represent $g_{2k}$, which run through all axial symmetries.
Let $N_0=1$ and $N_1=(0,n)$ represent the identity and the viewing half-turn.
\end{definition}
```

:::lemma_ "lem:quat_score" (lean := "Cayley.Projective.Represents.prod, Cayley.Projective.Represents.score, Cayley.Projective.positive_score, Cayley.Projective.choose") (uses := "def:charts, lem:step_orbit, thm:cayley_surj")
An orbit maximum can be written $`Q=Q_j(r)` with

$$`
|\langle N_e q_j(r)G_k,A_a\rangle|\le\|N_e\|\,\|A_j\|^2
\quad\text{for every }e,k,a.
`
:::

```tex
\begin{lemma}
\label{lem:quat_score}
\lean{Cayley.Projective.Represents.prod, Cayley.Projective.Represents.score, Cayley.Projective.positive_score, Cayley.Projective.choose}
\leanok
\uses{def:charts, lem:step_orbit, thm:cayley_surj}
An orbit maximum can be written $Q=Q_j(r)$ with
\[
 |\langle N_e q_j(r)G_k,A_a\rangle|\le\|N_e\|\,\|A_j\|^2
 \quad\text{for every }e,k,a.
\]
\end{lemma}
```

:::proof "lem:quat_score"
For either base and any quaternion $`q` representing $`X`, expanding the
rotation matrices gives
$`\|q\|^2\|A_j\|^2(1+\tr(B_j^T X))=4\langle q,A_j\rangle^2`.
The maximum is positive. Choose a base making the last diagonal entry of
$`B_j^T Q` nonnegative, then an axial symmetry making the sum of the first
two nonnegative. For the maximizing base, {bpref "thm:cayley_surj"}[]
therefore gives the desired Cayley vector.
Now $`\langle q_j(r),A_j\rangle=\|A_j\|^2`. Comparing with the competitor
and using multiplicativity of the quaternion norm gives the inequality.
:::

```tex
\begin{proof}
\leanok
For either base and any quaternion $q$ representing $X$, expanding the
rotation matrices gives
$\|q\|^2\|A_j\|^2(1+\tr(B_j^T X))=4\langle q,A_j\rangle^2$.
The maximum is positive. Choose a base making the last diagonal entry of
$B_j^T Q$ nonnegative, then an axial symmetry making the sum of the first
two nonnegative. For the maximizing base, Theorem~\ref{thm:cayley_surj}
therefore gives the desired Cayley vector.
Now $\langle q_j(r),A_j\rangle=\|A_j\|^2$. Comparing with the competitor
and using multiplicativity of the quaternion norm gives the inequality.
\end{proof}
```

:::lemma_ "lem:step_chart" (lean := "Cayley.Projective.phase, Cayley.Projective.planar, Cayley.Projective.Wins.bounds") (uses := "lem:quat_score, lem:theta1")
Set $`R_0=17/16` and $`R_1=1`. The winning chart satisfies
$`\max(|r_0|,|r_1|,2|r_2|)\le R_j`.
:::

```tex
\begin{lemma}
\label{lem:step_chart}
\lean{Cayley.Projective.phase, Cayley.Projective.planar, Cayley.Projective.Wins.bounds}
\leanok
\uses{lem:quat_score, lem:theta1}
Set $R_0=17/16$ and $R_1=1$. The winning chart satisfies
$\max(|r_0|,|r_1|,2|r_2|)\le R_j$.
\end{lemma}
```

:::proof "lem:step_chart"
Right multiplication by $`G_k` rotates the plane of the scalar and last
coordinates and the plane of the two middle coordinates.
For a planar vector choose the phase maximizing its absolute first coordinate.
Write $`(p,t)` for the components there. The two adjacent phases give
$`|p\cos\theta_1\pm t\sin\theta_1|\le |p|`. Thus
$`|t|\le (1-\cos\theta_1)|p|/\sin\theta_1\le 11|p|/50`.
Write $`L=1+(11/50)^2`. The squared length is at most $`Lp^2`.

Apply this estimate to the comparisons of {bpref "lem:quat_score"}[] with $`e=0`.
The two components are the scalar products of $`q_j(r)` and
$`q_j(r)(0,0,0,1)` with $`A_a`. For $`a=j` their squared sum is
$`\|A_j\|^4(1+r_2^2)`, so $`|r_2|\le 11/50`.
For $`a\ne j` it is $`\kappa(r_0^2+r_1^2)`.
Consequently $`r_0^2+r_1^2` is at most $`L/\kappa` in chart zero and
$`L\kappa` in chart one. Substitution of $`x,y` gives the stated bounds.
:::

```tex
\begin{proof}
\leanok
Right multiplication by $G_k$ rotates the plane of the scalar and last
coordinates and the plane of the two middle coordinates.
For a planar vector choose the phase maximizing its absolute first coordinate.
Write $(p,t)$ for the components there. The two adjacent phases give
$|p\cos\theta_1\pm t\sin\theta_1|\le |p|$. Thus
$|t|\le (1-\cos\theta_1)|p|/\sin\theta_1\le 11|p|/50$.
Write $L=1+(11/50)^2$. The squared length is at most $Lp^2$.

Apply this estimate to the comparisons of Lemma~\ref{lem:quat_score} with $e=0$.
The two components are the scalar products of $q_j(r)$ and
$q_j(r)(0,0,0,1)$ with $A_a$. For $a=j$ their squared sum is
$\|A_j\|^4(1+r_2^2)$, so $|r_2|\le 11/50$.
For $a\ne j$ it is $\kappa(r_0^2+r_1^2)$.
Consequently $r_0^2+r_1^2$ is at most $L/\kappa$ in chart zero and
$L\kappa$ in chart one. Substitution of $x,y$ gives the stated bounds.
\end{proof}
```

# The reduced domain

:::definition "def:reduced" (lean := "Cayley.Projective.Wins, Cayley.Projective.Cover") (uses := "lem:quat_score, lem:step_chart")
A tuple $`(u,v,j,r)` is *reduced* if $`(u,v)\in[0,1]^2`, $`j\in\{0,1\}`,
and $`r` satisfies the orbit inequalities of {bpref "lem:quat_score"}[]
and the bounds of {bpref "lem:step_chart"}[].
:::

```tex
\begin{definition}
\label{def:reduced}
\lean{Cayley.Projective.Wins, Cayley.Projective.Cover}
\leanok
\uses{lem:quat_score, lem:step_chart}
A tuple $(u,v,j,r)$ is \emph{reduced} if $(u,v)\in[0,1]^2$, $j\in\{0,1\}$,
and $r$ satisfies the orbit inequalities of Lemma~\ref{lem:quat_score}
and the bounds of Lemma~\ref{lem:step_chart}.
\end{definition}
```

:::theorem "thm:reduction" (lean := "Cayley.Projective.not_rupert_of_cover") (uses := "lem:exists_rup_pair, lem:step_outer, lem:step_orbit, lem:step_chart, def:reduced")
*Reduction.* If $`\PPP` is Rupert, then there is a reduced $`(u, v, j, r)` such that
$`(s,s\,Q_j(r))` is a Rupert pair for some $`s\in SO(3)` with $`s^T e_z`
a positive multiple of $`n(u,v)`.
:::

```tex
\begin{theorem}[Reduction]
\label{thm:reduction}
\lean{Cayley.Projective.not_rupert_of_cover}
\leanok
\uses{lem:exists_rup_pair, lem:step_outer, lem:step_orbit, lem:step_chart, def:reduced}
If $\PPP$ is Rupert, then there is a reduced $(u, v, j, r)$ such that
$(s,s\,Q_j(r))$ is a Rupert pair for some $s\in SO(3)$ with $s^T e_z$
a positive multiple of $n(u,v)$.
\end{theorem}
```

:::proof "thm:reduction"
{bpref "lem:exists_rup_pair"}[] gives a Rupert pair in $`SO(3)`. Apply Step A
({bpref "lem:step_outer"}[]), then Step B ({bpref "lem:step_orbit"}[]) to the
relative rotation. {bpref "lem:quat_score"}[] and {bpref "lem:step_chart"}[]
place the maximizer in one of the two bounded charts.
:::

```tex
\begin{proof}
\leanok
Lemma~\ref{lem:exists_rup_pair} gives a Rupert pair in $SO(3)$. Apply Step~A
(Lemma~\ref{lem:step_outer}), then Step~B (Lemma~\ref{lem:step_orbit}) to the
relative rotation. Lemmas~\ref{lem:quat_score} and~\ref{lem:step_chart}
place the maximizer in one of the two bounded charts.
\end{proof}
```

# Blowing up the alignments
%%%
tag := "sec:blowup"
%%%

The alignments $`Q=I` and $`Q=\tau` occur at $`r=0` in their respective charts.
Near them the separation margin can tend to zero. Separate the size of $`r`
from its direction using $`\rho=\max(|r_0|,|r_1|,2|r_2|)`.
At $`\rho=0` retain all directions as distinct boundary points.
This directional *blow-up* makes it possible to factor out the vanishing
radius in the contact test.

```tex
The alignments $Q=I$ and $Q=\tau$ occur at $r=0$ in their respective charts.
Near them the separation margin can tend to zero. Separate the size of $r$
from its direction using $\rho=\max(|r_0|,|r_1|,2|r_2|)$.
At $\rho=0$ retain all directions as distinct boundary points.
This directional \emph{blow-up} makes it possible to factor out the vanishing
radius in the contact test.
```

:::definition "def:faces" (lean := "Cayley.faceR, Cayley.squash, Cayley.rOf")
For a face index $`f\in\{0,\dots,5\}` let $`c_f(s_0,s_1)` be a point of
face $`f` of $`[-1,1]^3` with free coordinates $`(s_0,s_1)`. Put
$`D_*(d)=(d_0,d_1,d_2/2)`. The coordinates $`X=(u,v,s_0,s_1,\rho)` give
$`r=\rho c` with $`c=D_*(c_f(s_0,s_1))`.
For example, on the positive first face $`r=(\rho,\rho s_0,\rho s_1/2)`.
:::

```tex
\begin{definition}
\label{def:faces}
\lean{Cayley.faceR, Cayley.squash, Cayley.rOf}
\leanok
For a face index $f\in\{0,\dots,5\}$ let $c_f(s_0,s_1)$ be a point of
face $f$ of $[-1,1]^3$ with free coordinates $(s_0,s_1)$. Put
$D_*(d)=(d_0,d_1,d_2/2)$. The coordinates $X=(u,v,s_0,s_1,\rho)$ give
$r=\rho c$ with $c=D_*(c_f(s_0,s_1))$.
For example, on the positive first face $r=(\rho,\rho s_0,\rho s_1/2)$.
\end{definition}
```

:::lemma_ "lem:exists_face" (lean := "Cayley.exists_face") (uses := "def:faces")
Every $`r` with $`|r_i| \le R` for all $`i` is $`\rho\, c_f(s_0, s_1)` for some face $`f`,
some $`0 \le \rho \le R` and some $`|s_0|, |s_1| \le 1`.
:::

```tex
\begin{lemma}
\label{lem:exists_face}
\lean{Cayley.exists_face}
\leanok
\uses{def:faces}
Every $r$ with $|r_i| \le R$ for all $i$ is $\rho\, c_f(s_0, s_1)$ for some face $f$,
some $0 \le \rho \le R$ and some $|s_0|, |s_1| \le 1$.
\end{lemma}
```

:::proof "lem:exists_face"
Take $`\rho = \max_i |r_i|` and $`f` the face through $`r / \rho` (any face if $`r = 0`).
:::

```tex
\begin{proof}
\leanok
Take $\rho = \max_i |r_i|$ and $f$ the face through $r / \rho$ (any face if $r = 0$).
\end{proof}
```
