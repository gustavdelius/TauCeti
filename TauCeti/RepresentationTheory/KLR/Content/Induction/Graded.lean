/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.OuterTensor
public import TauCeti.RepresentationTheory.KLR.Concatenation.Grading
public import TauCeti.RepresentationTheory.KLR.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Content.Induction.Exact

/-!
# Graded induction for fixed-content quiver Hecke algebras

Let the parameters of the quiver Hecke algebras be homogeneous, so that the fixed-content algebras
`R(β)` are graded. For contents `β` of height `n` and `ν` of height `m`, the idempotent `e(β, ν)`
of `R(β + ν)` has degree zero and concatenation `ι : R(β) ⊗ R(ν) → e(β, ν) R(β + ν) e(β, ν)`
preserves total degree. Hence the induced module `R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N` of a graded
`R(β) ⊗ R(ν)`-module `N` is a graded `R(β + ν)`-module, in which `b ⊗ n` has degree `|b| + |n|`.
For graded modules `M` over `R(β)` and `N` over `R(ν)`, inducing the outer tensor product `M ⊠ N`
gives the induction product `M ∘ N`. Graded induction is left adjoint to graded restriction
`M ↦ e(β, ν) M`: a degree-zero map `f` out of the induced module corresponds to `x ↦ f(1 ⊗ x)`.

The tensor product `R(β) ⊗ R(ν)` has its ordinary multiplication; no Koszul signs occur. The colour
set is finite, as for the ungraded functor `TauCeti.KLR.QuiverHeckeAlgebra.inductionFunctor`.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.contentTensorGrading`: the total-degree grading of `R(β) ⊗ R(ν)`.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedInductionFunctor`: graded induction `N ↦ Ind_{β,ν} N`, as a
  functor.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedInductionTmul`: the tensor `b ⊗ x` in `Ind_{β,ν} N`.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedRestrictionFunctor`: graded restriction
  `M ↦ Res_{β,ν} M = e(β, ν) M`.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedInductionAdjunction`: graded Frobenius reciprocity.
* `TauCeti.KLR.QuiverHeckeAlgebra.inductionProduct`: the induction product `M ∘ N`.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.contentConcat_mem_grading`: concatenation of fixed-content
  algebras preserves degrees.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedInductionTmul_mem_piece`: `b ⊗ x` has degree `|b| + |x|`.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedInductionFunctor_map_hom_gradedInductionTmul`: the map
  induced by `g` sends `b ⊗ x` to `b ⊗ g x`.
* `TauCeti.KLR.QuiverHeckeAlgebra.gradedInductionFunctor_obj_hom_ext`: a map out of `Ind_{β,ν} N` is
  determined by its values on the tensors `1 ⊗ x`.
* `TauCeti.KLR.QuiverHeckeAlgebra.psi_prod_mul_concatIdempotent_mul_e_mem_gradedPiece`: the degree
  of a crossing `ψ_ω e(β, ν) e(q)` for a reduced word `ω`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6.
-/

public section

noncomputable section

open CategoryTheory TauCeti.GradedModuleCat
open scoped TensorProduct TauCeti.OuterGrading

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u₁ u₂ v w

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n m : ℕ) (β ν : I →₀ ℕ)

/-- The idempotent `e(β, ν)` has degree zero. -/
theorem concatIdempotent_mem_gradedPiece :
    concatIdempotent P n m β ν ∈ gradedPiece P (n + m) 0 := by
  rw [concatIdempotent_def]
  simpa using concat_tmul_mem_gradedPiece (contentIdempotent_mem_gradedPiece P β)
    (contentIdempotent_mem_gradedPiece P ν)

/-- The idempotent `e(β, ν)` has degree zero in `R(β + ν)`. -/
theorem contentConcatIdempotent_mem_contentGradedPiece :
    contentConcatIdempotent P n m β ν ∈ contentGradedPiece P (β + ν) 0 := by
  rw [mem_contentGradedPiece_iff, val_contentConcatIdempotent]
  exact concatIdempotent_mem_gradedPiece P n m β ν

section Crossings

variable {P n m β ν}

/-- The sequence idempotent `e(q)` moves through a shuffle crossing `ψ_ω e(β, ν)`. -/
theorem e_mul_psi_prod_mul_concatIdempotent (ω : List (Fin (n + m - 1)))
    (q : Fin (n + m) → I) :
    e q * ((ω.map psi).prod * concatIdempotent P n m β ν) =
      (ω.map psi).prod * concatIdempotent P n m β ν *
        (concatIdempotent P n m β ν * e (q ∘ (permCoxeterSystem (n + m)).wordProd ω)) := by
  rw [← mul_assoc, e_mul_psi_prod_wordProd, mul_assoc,
    ← (commute_concatIdempotent_e P n m β ν _).eq, mul_assoc,
    ← mul_assoc (concatIdempotent P n m β ν), (isIdempotentElem_concatIdempotent P n m β ν).eq]

/-- The crossing `ψ_ω e(β, ν) e(q)` of a reduced word `ω` is homogeneous, of the degree of the
permutation of `ω` at the colours `q`. -/
theorem psi_prod_mul_concatIdempotent_mul_e_mem_gradedPiece
    {ω : List (Fin (n + m - 1))} (hω : (permCoxeterSystem (n + m)).IsReduced ω)
    (q : Fin (n + m) → I) :
    (ω.map psi).prod * concatIdempotent P n m β ν * (concatIdempotent P n m β ν * e q) ∈
      gradedPiece P (n + m) (A.permutationDegree ((permCoxeterSystem (n + m)).wordProd ω) q) := by
  rw [mul_assoc, ← mul_assoc (concatIdempotent P n m β ν),
    (isIdempotentElem_concatIdempotent P n m β ν).eq, ← A.wordDegree_eq_permutationDegree ω hω]
  have h := psi_prod_mul_e_mem_gradedPiece P ω q
  rw [← Fin.append_castAdd_natAdd (f := q)] at h ⊢
  rw [concatIdempotent_mul_e_append]
  split_ifs
  · exact h
  · simp

end Crossings

variable [Fact P.IsHomogeneous]

/-- The total-degree grading of `R(β) ⊗ R(ν)`. -/
-- The module structures of the factors are taken from their ring structures, since that is the
-- grading over which outer tensor products of graded modules are formed; instance search finds
-- others, which agree with these only after unfolding. The type is left to be inferred for the
-- same reason.
abbrev contentTensorGrading :=
  @outerGrading k _ _ _ _
    Ring.toSemiring.toNonAssocSemiring.toNonUnitalNonAssocSemiring.toAddCommMonoid
    Ring.toSemiring.toNonAssocSemiring.toNonUnitalNonAssocSemiring.toAddCommMonoid
    Algebra.toModule Algebra.toModule _ _ (contentGradedPiece P (n := n) β)
    (contentGradedPiece P (n := m) ν) _ _

variable {n m β ν} in
/-- **Concatenation of fixed-content algebras is graded**: `ι : R(β) ⊗ R(ν) → R(β + ν)` preserves
total degree. -/
theorem contentConcat_mem_grading ⦃d : ℤ⦄
    ⦃z : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner⦄
    (hz : z ∈ contentTensorGrading P n m β ν d) :
    contentConcat P n m β ν z ∈ (isIdempotentElem_contentConcatIdempotent P n m β ν).grading
      (contentGradedPiece P (β + ν)) d := by
  refine InternalGrading.tensorProduct_piece_le_of_add_eq
    (C := ((isIdempotentElem_contentConcatIdempotent P n m β ν).grading
      (contentGradedPiece P (β + ν)) d).comap (contentConcat P n m β ν).toLinearMap) _ _
    (fun p q hpq x hx y hy ↦ ?_) hz
  rw [InternalGrading.ofDecomposition_piece, mem_contentGradedPiece_iff] at hx hy
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, IsIdempotentElem.mem_grading_iff,
    mem_contentGradedPiece_iff, val_val_contentConcat_tmul, ← hpq]
  exact concat_tmul_mem_gradedPiece hx hy

variable {P n m β ν}

variable (P n m β ν) in
/-- **Graded induction** `Ind_{β,ν} N = R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N`, as a functor from
graded modules over `R(β) ⊗ R(ν)` to graded modules over `R(β + ν)`. -/
abbrev gradedInductionFunctor :
    GradedModuleCat.{v} (contentTensorGrading P n m β ν) ⥤
      GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P (n := n + m) (β + ν)) :=
  (isIdempotentElem_contentConcatIdempotent P n m β ν).gradedInductionFunctor
    (𝒜 := contentTensorGrading P n m β ν)
    (contentConcatIdempotent_mem_contentGradedPiece P n m β ν) (contentConcat P n m β ν)
    (contentConcat_mem_grading P)

section Tensors

variable {N N' : GradedModuleCat.{v} (contentTensorGrading P n m β ν)}

/-- The tensor `b ⊗ x` in the graded induced module
`Ind_{β,ν} N = R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N`; it stands for `b e(β, ν) ⊗ x`. -/
-- The homomorphism `ι` is left to be read off the expected type: elaborating `contentConcat` first
-- compares two instance paths to the semiring structure of `R(β) ⊗ R(ν)`. For the same reason
-- `simp` and `rw` do not match the lemmas on `IsIdempotentElem.Induction.tmul` here, and those
-- below restate them.
def gradedInductionTmul
    (b : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner) (x : N) :
    (gradedInductionFunctor P n m β ν).obj N :=
  IsIdempotentElem.Induction.tmul (isIdempotentElem_contentConcatIdempotent P n m β ν) _ b x

variable (b c : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner)

/-- The tensor `b ⊗ x` is the tensor of induction along `ι` into the corner of `e(β, ν)`. -/
theorem gradedInductionTmul_def (x : N) :
    gradedInductionTmul b x = IsIdempotentElem.Induction.tmul
      (isIdempotentElem_contentConcatIdempotent P n m β ν) _ b x := (rfl)

/-- The tensor `b ⊗ x` of homogeneous elements has degree `|b| + |x|`. -/
theorem gradedInductionTmul_mem_piece {p q : ℤ} {b} {x : N}
    (hb : b ∈ contentGradedPiece P (n := n + m) (β + ν) p) (hx : x ∈ N.grading.piece q) :
    gradedInductionTmul b x ∈ ((gradedInductionFunctor P n m β ν).obj N).grading.piece (p + q) :=
  IsIdempotentElem.tmul_mem_gradedInductionObj_piece _ _ _ _ N hb hx

@[simp]
theorem zero_gradedInductionTmul (x : N) :
    gradedInductionTmul (P := P) (n := n) (m := m) (β := β) (ν := ν) 0 x = 0 :=
  IsIdempotentElem.Induction.zero_tmul x

@[simp]
theorem gradedInductionTmul_zero : gradedInductionTmul b (0 : N) = 0 :=
  IsIdempotentElem.Induction.tmul_zero b

theorem add_gradedInductionTmul (x : N) :
    gradedInductionTmul (b + c) x = gradedInductionTmul b x + gradedInductionTmul c x :=
  IsIdempotentElem.Induction.add_tmul b c x

theorem gradedInductionTmul_add (x y : N) :
    gradedInductionTmul b (x + y) = gradedInductionTmul b x + gradedInductionTmul b y :=
  IsIdempotentElem.Induction.tmul_add b x y

/-- `R(β + ν)` acts on the induced module by left multiplication on the first factor. -/
@[simp]
theorem smul_gradedInductionTmul (x : N) :
    c • gradedInductionTmul b x = gradedInductionTmul (c * b) x :=
  IsIdempotentElem.Induction.smul_tmul c b x

/-- The balancing relation: `a ∈ R(β) ⊗ R(ν)` moves across the tensor as its concatenation. -/
theorem gradedInductionTmul_smul
    (a : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) (x : N) :
    gradedInductionTmul b (a • x) = gradedInductionTmul (b * (contentConcat P n m β ν a).val) x :=
  IsIdempotentElem.Induction.tmul_smul b a x

/-- The idempotent `e(β, ν)` is absorbed by the first factor: `b e(β, ν) ⊗ x = b ⊗ x`. -/
@[simp]
theorem gradedInductionTmul_mul_contentConcatIdempotent (x : N) :
    gradedInductionTmul (b * contentConcatIdempotent P n m β ν) x = gradedInductionTmul b x :=
  IsIdempotentElem.Induction.tmul_mul_self b x

/-- The tensors `e(β, ν) ⊗ x` and `1 ⊗ x` agree. -/
@[simp]
theorem gradedInductionTmul_contentConcatIdempotent (x : N) :
    gradedInductionTmul (contentConcatIdempotent P n m β ν) x = gradedInductionTmul 1 x :=
  IsIdempotentElem.Induction.tmul_self x

/-- The tensor `b ⊗ x` is the multiple `b • (1 ⊗ x)`, so the tensors `1 ⊗ x` generate the induced
module. -/
theorem gradedInductionTmul_eq_smul_one_gradedInductionTmul (x : N) :
    gradedInductionTmul b x = b • gradedInductionTmul 1 x :=
  IsIdempotentElem.Induction.tmul_eq_smul_one_tmul b x

/-- Scalars from `R(β) ⊗ R(ν)` pass through `1 ⊗ -` along concatenation. -/
theorem one_gradedInductionTmul_smul
    (a : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) (x : N) :
    gradedInductionTmul 1 (a • x) =
      (contentConcat P n m β ν a).val • gradedInductionTmul 1 x :=
  IsIdempotentElem.Induction.one_tmul_smul a x

/-- To prove a statement about all elements of an induced module, it suffices to prove it for
tensors and to check that it is preserved by addition. -/
@[elab_as_elim]
theorem gradedInductionTmul_induction_on
    {C : (gradedInductionFunctor P n m β ν).obj N → Prop}
    (z : (gradedInductionFunctor P n m β ν).obj N)
    (tmul : ∀ b x, C (gradedInductionTmul b x)) (add : ∀ y z, C y → C z → C (y + z)) : C z :=
  IsIdempotentElem.Induction.induction_on z tmul add

/-- Two degree-zero maps out of an induced module are equal if they agree on the tensors
`1 ⊗ x`. -/
@[ext high]
theorem gradedInductionFunctor_obj_hom_ext
    {M : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P (n := n + m) (β + ν))}
    {f g : (gradedInductionFunctor P n m β ν).obj N ⟶ M}
    (h : ∀ x, f.hom (gradedInductionTmul 1 x) = g.hom (gradedInductionTmul 1 x)) : f = g :=
  GradedModuleCat.hom_ext (IsIdempotentElem.Induction.hom_ext h)

/-- The map of induced modules given by `g` sends `b ⊗ x` to `b ⊗ g x`. -/
@[simp]
theorem gradedInductionFunctor_map_hom_gradedInductionTmul (g : N ⟶ N') (x : N) :
    ((gradedInductionFunctor P n m β ν).map g).hom (gradedInductionTmul b x) =
      gradedInductionTmul b (g.hom x) :=
  IsIdempotentElem.gradedInductionFunctor_map_hom_tmul _ _ _ _ g b x

end Tensors

/-! ### Graded Frobenius reciprocity -/

variable (P n m β ν) in
/-- **Graded restriction** `Res_{β,ν} M = e(β, ν) M`, from graded modules over `R(β + ν)` to graded
modules over `R(β) ⊗ R(ν)`, which acts on `e(β, ν) M` through concatenation. -/
abbrev gradedRestrictionFunctor :
    GradedModuleCat.{v} (contentGradedPiece P (n := n + m) (β + ν)) ⥤
      GradedModuleCat.{v} (contentTensorGrading P n m β ν) :=
  (isIdempotentElem_contentConcatIdempotent P n m β ν).gradedCornerFunctor
      (contentConcatIdempotent_mem_contentGradedPiece P n m β ν) ⋙
    GradedModuleCat.restrictScalars (𝒜 := contentTensorGrading P n m β ν)
      (contentConcat P n m β ν) (contentConcat_mem_grading P)

section Restriction

variable {M M' : GradedModuleCat.{v} (contentGradedPiece P (n := n + m) (β + ν))}

/-- The grading of `e(β, ν) M` is inherited from `M`. -/
theorem mem_gradedRestrictionFunctor_obj_piece_iff {p : ℤ}
    (x : (gradedRestrictionFunctor P n m β ν).obj M) :
    x ∈ ((gradedRestrictionFunctor P n m β ν).obj M).grading.piece p ↔
      Subtype.val x ∈ M.grading.piece p :=
  (isIdempotentElem_contentConcatIdempotent P n m β ν).mem_gradedCornerObj_piece_iff
    (contentConcatIdempotent_mem_contentGradedPiece P n m β ν) M

/-- `R(β) ⊗ R(ν)` acts on `e(β, ν) M` through concatenation. -/
theorem coe_gradedRestrictionFunctor_obj_smul
    (a : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)
    (x : (gradedRestrictionFunctor P n m β ν).obj M) :
    Subtype.val (a • x) = (contentConcat P n m β ν a).val • Subtype.val x :=
  (rfl)

/-- Graded restriction sends `g` to its restriction `e(β, ν) M → e(β, ν) M'`. -/
theorem coe_gradedRestrictionFunctor_map_hom_apply (g : M ⟶ M')
    (x : (gradedRestrictionFunctor P n m β ν).obj M) :
    Subtype.val (((gradedRestrictionFunctor P n m β ν).map g).hom x) = g.hom (Subtype.val x) :=
  IsIdempotentElem.coe_gradedCornerFunctor_map_hom_apply _ _ g x

end Restriction

variable (P n m β ν) in
/-- **Graded Frobenius reciprocity**: degree-zero maps `Ind_{β,ν} N → M` correspond to degree-zero
maps `N → Res_{β,ν} M`. -/
def gradedInductionAdjunction :
    gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P n m β ν ⊣
      gradedRestrictionFunctor.{u₁, u₂, max u₁ u₂ v} P n m β ν :=
  IsIdempotentElem.gradedInductionAdjunction _ _ _ _

section Reciprocity

variable {N : GradedModuleCat.{max u₁ u₂ v} (contentTensorGrading P n m β ν)}
  {M : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P (n := n + m) (β + ν))}

/-- Graded Frobenius reciprocity sends `f : Ind_{β,ν} N → M` to `x ↦ f(1 ⊗ x)`. Not `@[simp]`: the
type of its left-hand side mentions the composite restriction functor, which `simp` unfolds. -/
theorem coe_gradedInductionAdjunction_homEquiv_apply
    (f : (gradedInductionFunctor P n m β ν).obj N ⟶ M) (x : N) :
    Subtype.val (((gradedInductionAdjunction P n m β ν).homEquiv N M f).hom x) =
      f.hom (gradedInductionTmul 1 x) :=
  IsIdempotentElem.coe_gradedInductionAdjunction_homEquiv_apply _ _ _ _ f x

/-- The inverse of graded Frobenius reciprocity sends `g : N → Res_{β,ν} M` to the map
`b ⊗ x ↦ b • g x` out of the induced module. Not `@[simp]`, for the same reason. -/
theorem gradedInductionAdjunction_homEquiv_symm_apply_gradedInductionTmul
    (g : N ⟶ (gradedRestrictionFunctor P n m β ν).obj M)
    (b : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner) (x : N) :
    (((gradedInductionAdjunction P n m β ν).homEquiv N M).symm g).hom (gradedInductionTmul b x) =
      b • Subtype.val (g.hom x) :=
  IsIdempotentElem.gradedInductionAdjunction_homEquiv_symm_apply_tmul _ _ _ _ g b x

end Reciprocity

/-- Graded induction preserves finiteness over the base ring. -/
instance finite_gradedInductionFunctor_obj
    (N : GradedModuleCat.{v} (contentTensorGrading P n m β ν)) [Module.Finite k N] :
    Module.Finite k ((gradedInductionFunctor P n m β ν).obj N) :=
  IsIdempotentElem.finite_gradedInductionObj _ _ _ _ N

/-- **The induction product** `M ∘ N = Ind_{β,ν} (M ⊠ N)` of a graded `R(β)`-module and a graded
`R(ν)`-module. -/
abbrev inductionProduct (M : GradedModuleCat.{v} (contentGradedPiece P (n := n) β))
    (N : GradedModuleCat.{w} (contentGradedPiece P (n := m) ν)) :
    GradedModuleCat.{max u₁ u₂ v w} (contentGradedPiece P (n := n + m) (β + ν)) :=
  (gradedInductionFunctor P n m β ν).obj (outerTensorObj M N)

/-- The induction product is the graded induction of the outer tensor product. -/
theorem inductionProduct_def (M : GradedModuleCat.{v} (contentGradedPiece P (n := n) β))
    (N : GradedModuleCat.{w} (contentGradedPiece P (n := m) ν)) :
    inductionProduct M N = (gradedInductionFunctor P n m β ν).obj (outerTensorObj M N) := (rfl)

end TauCeti.KLR.QuiverHeckeAlgebra
