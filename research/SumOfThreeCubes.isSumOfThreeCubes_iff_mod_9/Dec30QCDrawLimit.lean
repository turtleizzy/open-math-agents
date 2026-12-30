import Dec30QCDrawBatch
import Dec30QCKitRow

/-! A single family of compatible rows at every modulus via an ultrafilter limit of finite prefixes. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

open Filter

variable {m : ℤ} {C β σ : ℝ} {M q : ℕ}

noncomputable abbrev U := (hyperfilter ℕ).toFilter

theorem large (hq : 0 < q) : ∀ᶠ n in U, q ∣ Nat.factorial n := by
  filter_upwards [(eventually_ge_atTop q).filter_mono Nat.hyperfilter_le_atTop] with n hn
  exact Nat.dvd_factorial hq hn

theorem stabilize (F : ℕ → Vec) (h : ∀ n, sz (F n) ≤ (q:ℤ)^2) :
    ∃ T, ∀ᶠ n in U, F n = T := by
  let s := Window (q^2) 1
  have e : ∀ᶠ n in U, ∃ v ∈ (s:Set Vec), F n = v :=
    Eventually.of_forall fun n => ⟨F n,inside (by exact_mod_cast h n),rfl⟩
  obtain ⟨v,_,f⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f:=hyperfilter ℕ) s.finite_toSet).mp e
  exact ⟨v,f⟩

theorem limit_row {F : ℕ → ℕ → Vec} (h : ∀ n, Prefix m (Nat.factorial n) (F n))
    {T : ℕ → Vec} (u : ∀ q, ∀ᶠ n in U, F n q = T q) :
    Kit.Row m Set.univ T ∧ ∀ q : ℕ, sz (T q) ≤ (q:ℤ)^2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro q p
    obtain ⟨n,d,e⟩ := ((large p.1).and (u q)).exists
    rw [← e]
    exact (h n).hit q d
  · intro q r p d
    obtain ⟨n,e,f,g⟩ := ((large p.1).and ((u q).and (u r))).exists
    rw [← f,← g]
    exact (h n).compat q r e d
  intro q
  obtain ⟨n,e⟩ := (u q).exists
  rw [← e]
  exact (h n).small q

structure Family (m : ℤ) (M : ℕ) (β σ : ℝ) (C : ℝ) (T : Fin M → ℕ → Vec) : Prop where
  pos : 0 < C
  row : ∀ i, Kit.Row m Set.univ (T i)
  bound : ∀ i (q : ℕ), sz (T i q) ≤ (q:ℤ)^2
  gap : ∀ I : Finset (Fin M), I.Nonempty → ∀ q : Fin M → ℕ,
    (∀ i ∈ I, 0 < q i ∧ ¬ Guard C β (q i) (T i (q i))) → Gap σ I q

theorem families (h : Kit.GoodTarget m) (M : ℕ)
    (hb : 0 ≤ β) (hs : 0 < σ) (ht : σ+3*β < 2) :
    ∃ C T, Family m M β σ C T := by
  obtain ⟨C,cp,p⟩ := batches h M hb hs ht
  choose F a b using fun n => p (Nat.factorial n) (Nat.factorial_pos n)
  choose T u using fun i q => stabilize (fun n => F n i q) (fun n => (a n i).small q)
  have t (i) := limit_row (F:=fun n => F n i) (fun n => a n i) (u i)
  refine ⟨C,T,cp,fun i => (t i).1,fun i => (t i).2,?_⟩
  intro I hi q bad
  have g : ∀ᶠ n in U, ∀ i ∈ I, q i ∣ Nat.factorial n ∧ F n i (q i) = T i (q i) :=
    (eventually_all_finset I).mpr fun i e => (large (bad i e).1).and (u i _)
  obtain ⟨n,d⟩ := g.exists
  exact b n I hi q fun i e => ⟨(d i e).1,by rw [(d i e).2]; exact (bad i e).2⟩

#print axioms families

end Draw

end ThreeCubesResearch.QC
