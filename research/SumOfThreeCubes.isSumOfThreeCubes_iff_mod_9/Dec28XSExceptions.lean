import Dec28XSCompose

/-! Congruences omitting any set of levels with a positive relative gap. -/
namespace ThreeCubesResearch.XS.Sparse

open Filter

variable {C : ℕ} {S : Set ℕ} {n : ℤ}

def Apart (x y z : Digits) (n : ℤ) (S : Set ℕ) : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ j ≥ M, j ∉ S →
    (2:ℤ)^(j+r) ∣ x.val j^3 + y.val j^3 + z.val j^3 - n

theorem Gap.outside (g : Gap S C) (M : ℕ) : ∃ j ≥ M, j∉S := by
  by_contra! h
  have e := g.wide (M+C) (h _ (by omega)) (M+C+1) (h _ (by omega)) (by omega)
  nlinarith

theorem Gap.shift (g : Gap S C) (M : ℕ) : Gap {j : ℕ | M≤j ∧ j+1∈S} C := by
  refine ⟨g.pos,?_⟩
  intro a ha b hb e
  have d := g.wide (a+1) ha.2 (b+1) hb.2 (by omega)
  nlinarith

variable {x y z : Digits}

theorem Apart.value (acc : Apart x y z n S) (g : Gap S C) :
    x.point^3+y.point^3+z.point^3=n := by
  suffices h : x.lim^3+y.lim^3+z.lim^3=n by
    have e := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) h
    simpa [Digits.point] using e
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  obtain ⟨M,hM⟩ := acc 0
  obtain ⟨j,hj,ok⟩ := g.outside (max r M)
  obtain ⟨hr,hm⟩ := max_le_iff.mp hj
  have d : (2:ℤ)^r ∣ x.val j^3+y.val j^3+z.val j^3-n :=
    (pow_dvd_pow _ hr).trans (hM j hm ok)
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^r)).mpr (by simpa using d)
  simp only [map_add,map_pow,map_intCast,x.read hr,y.read hr,z.read hr]
  push_cast at eq
  exact sub_eq_zero.mp eq

theorem Apart.tangent_mod (acc : Apart x y z n S) (r : ℕ) :
    ∀ᶠ j : ℕ in atTop, j∉S → j+1∉S →
      PadicInt.toZModPow (p:=2) r
        (3*((x.step j:ℤ_[2])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2))=0 := by
  obtain ⟨M,hM⟩ := acc r
  apply eventually_atTop.mpr
  refine ⟨max r M,?_⟩
  intro j hj sj sk
  obtain ⟨hr,hm⟩ := max_le_iff.mp hj
  have k := hM (j+1) (by omega) sk
  rw [x.next,y.next,z.next] at k
  have d := tangent_dvd _ _ _ _ _ _ n hr (hM j hm sj) k
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^r)).mpr (by simpa using d)
  simp only [map_mul,map_add,map_pow,map_intCast,map_ofNat,x.read hr,y.read hr,z.read hr]
  push_cast at e
  exact e

theorem Apart.tangent (acc : Apart x y z n S) :
    ∃ M : ℕ, ∀ j ≥ M, j∉S → j+1∉S →
      (x.step j:ℤ_[2])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2=0 := by
  let T := Finset.Icc (-2:ℤ) 2
  have all : ∀ᶠ j : ℕ in atTop, ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
      j∉S → j+1∉S → x.step j=a → y.step j=b → z.step j=c →
      a*x.lim^2+b*y.lim^2+c*z.lim^2=0 := by
    simp only [Finset.eventually_all]
    intro a _ b _ c _
    by_cases h : 3*(a*x.lim^2+b*y.lim^2+c*z.lim^2)=0
    · have d := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact Eventually.of_forall (fun _ _ _ _ _ _ => d)
    · rw [← PadicInt.ext_of_toZModPow] at h
      push Not at h
      obtain ⟨r,hr⟩ := h
      filter_upwards [acc.tangent_mod r] with j hj sj sk ha hb hc
      specialize hj sj sk
      rw [ha,hb,hc] at hj
      exact (hr (by rw [map_zero]; exact hj)).elim
  apply eventually_atTop.mp
  filter_upwards [all] with j hj sj sk
  have mem (d : Digits) : d.step j ∈ T := Finset.mem_Icc.mpr (abs_le.mp (d.short j))
  exact hj _ (mem x) _ (mem y) _ (mem z) sj sk rfl rfl rfl

#print axioms Apart.tangent
end ThreeCubesResearch.XS.Sparse
