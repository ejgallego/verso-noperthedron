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

#doc (Manual) "The case analysis and the main theorem" =>

%%%
tag := "chap:main"
%%%

# Root boxes

:::definition "def:root_boxes" (lean := "Cayley.Checker.rootBox") (uses := "def:box")
Each of the two charts has six root boxes, one per face.
Each has $`(u,v)\in[0,1]^2` and $`(s_0,s_1)\in[-1,1]^2`.
The radial intervals are $`[0,17/16]` in chart zero and $`[0,1]` in chart one.
:::

```tex
\begin{definition}
\label{def:root_boxes}
\lean{Cayley.Checker.rootBox}
\leanok
\uses{def:box}
Each of the two charts has six root boxes, one per face.
Each has $(u,v)\in[0,1]^2$ and $(s_0,s_1)\in[-1,1]^2$.
The radial intervals are $[0,17/16]$ in chart zero and $[0,1]$ in chart one.
\end{definition}
```

:::lemma_ "lem:cover" (lean := "Cayley.Projective.mem_root, Cayley.Projective.root_inv, Cayley.Projective.sufficient") (uses := "def:root_boxes, def:reduced, def:bad, lem:exists_face")
*Coverage.* Every reduced $`(u, v, j, r)` is an admissible point of one of the root boxes of chart $`j`.
:::

```tex
\begin{lemma}[Coverage]
\label{lem:cover}
\lean{Cayley.Projective.mem_root, Cayley.Projective.root_inv, Cayley.Projective.sufficient}
\leanok
\uses{def:root_boxes, def:reduced, def:bad, lem:exists_face}
Every reduced $(u, v, j, r)$ is an admissible point of one of the root boxes of chart $j$.
\end{lemma}
```

:::proof "lem:cover"
The view already lies in the unit square.
Apply {bpref "lem:exists_face"}[] to $`(r_0,r_1,2r_2)` with the bound
$`R_j` of {bpref "lem:step_chart"}[]. Scaling the last component back by
one half gives the required coordinates.
:::

```tex
\begin{proof}
\leanok
The view already lies in the unit square.
Apply Lemma~\ref{lem:exists_face} to $(r_0,r_1,2r_2)$ with the bound
$R_j$ of Lemma~\ref{lem:step_chart}. Scaling the last component back by
one half gives the required coordinates.
\end{proof}
```

# The tree walk

:::definition "def:kcheck" (lean := "Cayley.Checker.Tree, Cayley.Checker.Box.split, Cayley.Checker.checkTree") (uses := "def:gap_leaf, def:dom_leaf")
A certificate tree has internal nodes that split a box in half along one coordinate,
and leaves that are witness leaves or domain leaves. A tree is *accepted* on a box if
every leaf passes on its sub-box.
:::

```tex
\begin{definition}
\label{def:kcheck}
\lean{Cayley.Checker.Tree, Cayley.Checker.Box.split, Cayley.Checker.checkTree}
\leanok
\uses{def:gap_leaf, def:dom_leaf}
A certificate tree has internal nodes that split a box in half along one coordinate,
and leaves that are witness leaves or domain leaves. A tree is \emph{accepted} on a box if
every leaf passes on its sub-box.
\end{definition}
```

Splitting halves one radius $`h_i`; if $`h_i` is odd, the scale $`K` is first increased by one
and all centres and radii are doubled, so that box coordinates stay integers. The halves
again satisfy the bounds of {bpref "def:box"}[], and so do the root boxes.

```tex
Splitting halves one radius $h_i$; if $h_i$ is odd, the scale $K$ is first increased by one
and all centres and radii are doubled, so that box coordinates stay integers. The halves
again satisfy the bounds of Definition~\ref{def:box}, and so do the root boxes.
```

:::lemma_ "lem:split_cover" (lean := "Cayley.split_cover, Cayley.split_inv") (uses := "def:kcheck")
Every point of a box is a point of one of its two halves.
:::

```tex
\begin{lemma}
\label{lem:split_cover}
\lean{Cayley.split_cover, Cayley.split_inv}
\leanok
\uses{def:kcheck}
Every point of a box is a point of one of its two halves.
\end{lemma}
```

:::proof "lem:split_cover"
If $`2^K X_d \le c_d` the point lies in the lower half, otherwise in the upper half; the
other coordinates are unchanged (or all doubled, when the scale is increased).
:::

```tex
\begin{proof}
\leanok
If $2^K X_d \le c_d$ the point lies in the lower half, otherwise in the upper half; the
other coordinates are unchanged (or all doubled, when the scale is increased).
\end{proof}
```

:::theorem "thm:walk" (lean := "Cayley.Projective.tree_sound") (uses := "lem:split_cover, thm:gap_leaf_sound, thm:dom_leaf_sound, def:bad")
If a tree is accepted on a box, then the box is covered.
:::

```tex
\begin{theorem}
\label{thm:walk}
\lean{Cayley.Projective.tree_sound}
\leanok
\uses{lem:split_cover, thm:gap_leaf_sound, thm:dom_leaf_sound, def:bad}
If a tree is accepted on a box, then the box is covered.
\end{theorem}
```

:::proof "thm:walk"
Induction on the tree, using {bpref "lem:split_cover"}[] at the internal nodes and
{bpref "thm:gap_leaf_sound"}[] and {bpref "thm:dom_leaf_sound"}[]
at the leaves.
:::

```tex
\begin{proof}
\leanok
Induction on the tree, using Lemma~\ref{lem:split_cover} at the internal nodes and
Theorems~\ref{thm:gap_leaf_sound} and~\ref{thm:dom_leaf_sound}
at the leaves.
\end{proof}
```

# Checking small subtrees

:::definition "def:certified" (lean := "Cayley.Checker.Certified, Cayley.Checker.certified_chunk") (uses := "def:kcheck")
A box is *certified* if there exists a tree accepted on that box.
:::

```tex
\begin{definition}
\label{def:certified}
\lean{Cayley.Checker.Certified, Cayley.Checker.certified_chunk}
\leanok
\uses{def:kcheck}
A box is \emph{certified} if there exists a tree accepted on that box.
\end{definition}
```

:::lemma_ "lem:certified_split" (lean := "Cayley.Checker.certified_split") (uses := "def:certified")
If both halves of a split are certified then the parent box is certified.
:::

```tex
\begin{lemma}
\label{lem:certified_split}
\lean{Cayley.Checker.certified_split}
\leanok
\uses{def:certified}
If both halves of a split are certified then the parent box is certified.
\end{lemma}
```

:::proof "lem:certified_split"
Choose an accepted tree for each half. Join them under a single split along
the chosen coordinate. The checker accepts the resulting tree because it
accepts both subtrees.
:::

```tex
\begin{proof}
\leanok
Choose an accepted tree for each half. Join them under a single split along
the chosen coordinate. The checker accepts the resulting tree because it
accepts both subtrees.
\end{proof}
```

Each root box is split four times along every branch, giving 16 pieces that
can be processed in parallel. For each piece a floating-point search in Lean
finds a tree. To propose a normal the search evaluates the polarized
numerator from Chapter {ref "chap:polybounds"}[Quadratic forms on a box] on each unordered pair of
corners. When the polarized denominator $`d` is positive, dividing the
numerator by $`d` gives a point whose support comparison is linear in
the normal. The search clips a polygon of candidate normals using
these inequalities. A nonpositive $`d` leads to further subdivision.

```tex
Each root box is split four times along every branch, giving 16 pieces that
can be processed in parallel. For each piece a floating-point search in Lean
finds a tree. To propose a normal the search evaluates the polarized
numerator from Chapter~\ref{chap:polybounds} on each unordered pair of
corners. When the polarized denominator $d$ is positive, dividing the
numerator by $d$ gives a point whose support comparison is linear in
the normal. The search clips a polygon of candidate normals using
these inequalities. A nonpositive $d$ leads to further subdivision.
```

The search is untrusted. The elaborator submits small subtrees
of at most 16 leaves to the Lean kernel. For each such subtree the proposed
proof of acceptance is `Eq.refl true`, so the kernel must reduce the
integer checker to `true`. {bpref "lem:certified_split"}[] then
combines these results into certificates for the root boxes without repeating
the leaf checks.

```tex
The search is untrusted. The elaborator submits small subtrees
of at most 16 leaves to the Lean kernel. For each such subtree the proposed
proof of acceptance is \texttt{Eq.refl true}, so the kernel must reduce the
integer checker to \texttt{true}. Lemma~\ref{lem:certified_split} then
combines these results into certificates for the root boxes without repeating
the leaf checks.
```

# The main theorem

:::theorem "thm:kernel_sound" (lean := "Cayley.kernel_sound") (uses := "thm:reduction, lem:cover, thm:walk, thm:two_normals, def:certified")
*Soundness.* If each of the 12 root boxes is certified, then $`\PPP` is not Rupert.
:::

```tex
\begin{theorem}[Soundness]
\label{thm:kernel_sound}
\lean{Cayley.kernel_sound}
\leanok
\uses{thm:reduction, lem:cover, thm:walk, thm:two_normals, def:certified}
If each of the 12 root boxes is certified, then $\PPP$ is not Rupert.
\end{theorem}
```

:::proof "thm:kernel_sound"
If $`\PPP` were Rupert, {bpref "thm:reduction"}[] would give a reduced
$`(u, v, j, r)` with a Rupert pair. By {bpref "lem:cover"}[] it is a point of a root box,
where {bpref "thm:walk"}[] supplies two separating normals. This contradicts
{bpref "thm:two_normals"}[].
:::

```tex
\begin{proof}
\leanok
If $\PPP$ were Rupert, Theorem~\ref{thm:reduction} would give a reduced
$(u, v, j, r)$ with a Rupert pair. By Lemma~\ref{lem:cover} it is a point of a root box,
where Theorem~\ref{thm:walk} supplies two separating normals. This contradicts
Theorem~\ref{thm:two_normals}.
\end{proof}
```

:::theorem "thm:main" (uses := "thm:kernel_sound, lem:certified_split, lemma:nopert_interior, def:exists_non_rupert")
The Noperthedron is not Rupert. Hence there is a convex polyhedron with
nonempty interior that is not Rupert.
:::

```tex
\begin{theorem}
\label{thm:main}
\leanok
\uses{thm:kernel_sound, lem:certified_split, lemma:nopert_interior, def:exists_non_rupert}
The Noperthedron is not Rupert. Hence there is a convex polyhedron with
nonempty interior that is not Rupert.
\end{theorem}
```

:::proof "thm:main"
Apply {bpref "thm:kernel_sound"}[] to the 12 certificates assembled using
{bpref "lem:certified_split"}[], then use {bpref "lemma:nopert_interior"}[].
The final Lean proofs are in
[CayleyKernel/Main.lean](https://github.com/jcreedcmu/Noperthedron/blob/main/CayleyKernel/Main.lean).
:::

```tex
\begin{proof}
\leanok
Apply Theorem~\ref{thm:kernel_sound} to the 12 certificates assembled using
Lemma~\ref{lem:certified_split}, then use Lemma~\ref{lemma:nopert_interior}.
The final Lean proofs are in
\href{https://github.com/jcreedcmu/Noperthedron/blob/main/CayleyKernel/Main.lean}{\texttt{CayleyKernel/Main.lean}}.
\end{proof}
```
