module

public import DKSpatial.Bounded
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

namespace Upper
open Filter Topology

/-- Continue one simple zero by inverting the map that remembers the parameter. -/
private theorem continue_zero (F G : X → Y) (p : X) (hz : F p = 0)
    (hF : ∃ A : X →L[ℝ] Y, HasStrictFDerivAt F A p ∧ Function.Injective A)
    (hG : ContDiff ℝ 1 G) :
    ∃ q : ℝ → X, Tendsto q (𝓝 0) (𝓝 p) ∧ ∀ᶠ t in 𝓝 0, F (q t) + t • G (q t) = 0 := by
  obtain ⟨A, hd, ha⟩ := hF
  let L : ℝ × X → ℝ × Y := fun z => (z.1, F z.2 + z.1 • G z.2)
  have hL : ∃ D : (ℝ × X) →L[ℝ] (ℝ × Y),
      HasStrictFDerivAt L D (0, p) ∧ Function.Injective D := by
    have ht := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), p))
    have hx := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), p))
    have hg := hG.hasStrictFDerivAt (x := p) one_ne_zero
    refine ⟨_, ht.prodMk ((hd.comp _ hx).fun_add (ht.fun_smul (hg.comp _ hx))), ?_⟩
    rintro ⟨t, x⟩ ⟨u, y⟩ h
    change (t, A x + ((0 : ℝ) • fderiv ℝ G p x + t • G p)) =
           (u, A y + ((0 : ℝ) • fderiv ℝ G p y + u • G p)) at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    exact Prod.ext rfl (ha (add_right_cancel (by simpa only [zero_smul, zero_add] using h')))
  obtain ⟨D, hdL, hinj⟩ := hL
  have hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ (ℝ × Y) := by
    simp [X, Y, Bl, Coord, EqI, Module.finrank_prod, Module.finrank_pi_fintype]
  let e := (D.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have he : HasStrictFDerivAt L (e : (ℝ × X) →L[ℝ] (ℝ × Y)) (0, p) := hdL
  let J := he.localInverse L e (0, p)
  have ht : Tendsto (fun t : ℝ => (t, (0 : Y))) (𝓝 0) (𝓝 (L (0, p))) := by
    simp only [L, hz, zero_smul, add_zero]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun t => (J (t, 0)).2, (he.localInverse_tendsto.comp ht).snd_nhds, ?_⟩
  filter_upwards [ht.eventually he.eventually_right_inverse] with t h
  change ((J (t, 0)).1, F (J (t, 0)).2 + (J (t, 0)).1 • G (J (t, 0)).2) = (t, 0) at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rw [h₁] at h₂
  exact h₂

/-- A common parameter outside any finite set preserves 161 distinct zeros. -/
private theorem persistence_or_fixed (F G : X → Y) (p : Fin 161 → X) (hi : Function.Injective p)
    (hz : ∀ i, F (p i) = 0)
    (hF : ∀ i, G (p i) = 0 ∨ ∃ A : X →L[ℝ] Y, HasStrictFDerivAt F A (p i) ∧ Function.Injective A)
    (hG : ContDiff ℝ 1 G) (s : Set ℝ) (hs : s.Finite) :
    ∃ t : ℝ, t ∉ s ∧ ∃ q : Fin 161 → X, Function.Injective q ∧
      ∀ i, F (q i) + t • G (q i) = 0 := by
  have hpaths (i : Fin 161) : ∃ q : ℝ → X, Tendsto q (𝓝 0) (𝓝 (p i)) ∧
      ∀ᶠ t in 𝓝 0, F (q t) + t • G (q t) = 0 := by
    rcases hF i with h | h
    · exact ⟨fun _ => p i, tendsto_const_nhds, Eventually.of_forall fun _ => by simp [hz, h]⟩
    · exact continue_zero F G (p i) (hz i) h hG
  choose q hq hroot using hpaths
  have hsep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, q i t = q j t → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hne := ((hq i).sub (hq j)).eventually_ne (sub_ne_zero.mpr (hi.ne h))
    exact hne.mono fun _ h' heq => (h' (sub_eq_zero.mpr heq)).elim
  have hout : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∉ s := by
    apply Eventually.filter_mono (nhdsNE_le_cofinite 0)
    simpa [eventually_cofinite] using hs
  obtain ⟨t, ht, h₁, h₂⟩ :=
    (hout.and ((hsep.and (eventually_all.mpr hroot)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t, ht, fun i => q i t, fun {i j} => h₁ i j, h₂⟩

/-- A common parameter outside any finite set preserves 161 distinct zeros. -/
theorem persistence (F G : X → Y) (p : Fin 161 → X) (hi : Function.Injective p)
    (hz : ∀ i, F (p i) = 0)
    (hF : ∀ i, ∃ A : X →L[ℝ] Y, HasStrictFDerivAt F A (p i) ∧ Function.Injective A)
    (hG : ContDiff ℝ 1 G) (s : Set ℝ) (hs : s.Finite) :
    ∃ t : ℝ, t ∉ s ∧ ∃ q : Fin 161 → X, Function.Injective q ∧
      ∀ i, F (q i) + t • G (q i) = 0 := by
  exact persistence_or_fixed F G p hi hz (fun i => Or.inr (hF i)) hG s hs

/-- Translate the perturbation so the last zero stays fixed, even if it is singular. -/
theorem persistence_extra (F G : X → Y) (p : Fin 161 → X) (hi : Function.Injective p)
    (hz : ∀ i, F (p i) = 0)
    (hF : ∀ i : Fin 161, i.val < 160 →
      ∃ A : X →L[ℝ] Y, HasStrictFDerivAt F A (p i) ∧ Function.Injective A)
    (hG : ContDiff ℝ 1 G) (z : X) (hGz : G z = 0) (s : Set ℝ) (hs : s.Finite) :
    ∃ t : ℝ, t ∉ s ∧ ∃ q : Fin 161 → X, Function.Injective q ∧
      ∀ i, F (q i + (p 160 - z)) + t • G (q i) = 0 := by
  let a := p 160 - z
  let K : X → Y := fun x => G (x - a)
  have hk : ContDiff ℝ 1 K := hG.comp (contDiff_id.sub (contDiff_const (c := a)))
  have h (i : Fin 161) : K (p i) = 0 ∨
      ∃ A : X →L[ℝ] Y, HasStrictFDerivAt F A (p i) ∧ Function.Injective A := by
    by_cases hlt : i.val < 160
    · exact Or.inr (hF i hlt)
    · have heq : i = 160 := Fin.ext (by change i.val = 160; omega)
      left
      simp [K, a, heq, hGz]
  obtain ⟨t, ht, q, hq, hr⟩ := persistence_or_fixed F K p hi hz h hk s hs
  refine ⟨t, ht, fun i => q i - a, fun {_ _} he => hq (sub_left_inj.mp he), fun i => ?_⟩
  change F (q i - a + a) + t • K (q i) = 0
  rw [sub_add_cancel]
  exact hr i

/-- Translations preserve the bound on each block degree. -/
theorem Bdd.shift {d : Deg} {f : Fn} (hf : Bdd d f) (a : X) :
    Bdd d (fun x => f (x + a)) := by
  induction hf with
  | const _ r => exact .const _ r
  | add _ _ ih ik => exact .add ih ik
  | scale r _ ih => exact .scale r ih
  | times b j _ hle ih =>
    have hv : Bdd (wt b) (fun x => varF b j (x + a)) :=
      .add (var_bdd b j) (.const _ (a b j))
    exact (hv.mul ih).mono ((add_comm _ _).le.trans hle)

end Upper
