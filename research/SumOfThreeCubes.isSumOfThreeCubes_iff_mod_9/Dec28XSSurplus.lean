import Dec28XSLacunary

/-!
The relative gap and the omitted levels can both depend on the requested
surplus. This proof extracts a single threshold from the finite digit set.
-/
namespace ThreeCubesResearch.XS.Sparse
open Filter

variable {x y z : Digits} {n : ℤ}

theorem detect_one (u : ℤ_[2]) :
    ∀ᶠ r : ℕ in atTop, PadicInt.toZModPow (p:=2) r u=0 → u=0 := by
  by_cases h : u=0
  · exact Eventually.of_forall (fun _ _ => h)
  rw [←PadicInt.ext_of_toZModPow] at h
  push Not at h
  obtain ⟨k,hk⟩ := h
  filter_upwards [eventually_ge_atTop k] with r hr e
  apply (hk _).elim
  rw [←PadicInt.cast_toZModPow k r hr,e,map_zero]
  simp

theorem threshold (x y z : Digits) : ∃ r : ℕ, ∀ j : ℕ,
    PadicInt.toZModPow (p:=2) r
      (3*((x.step j:ℤ_[2])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2))=0 →
      (x.step j:ℤ_[2])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2=0 := by
  let T := Finset.Icc (-2:ℤ) 2
  have ok : ∀ᶠ r : ℕ in atTop, ∀ a∈T, ∀ b∈T, ∀ c∈T,
      PadicInt.toZModPow (p:=2) r (3*(a*x.lim^2+b*y.lim^2+c*z.lim^2))=0 →
      a*x.lim^2+b*y.lim^2+c*z.lim^2=0 := by
    simp only [Finset.eventually_all]
    intro a _ b _ c _
    filter_upwards [detect_one (3*(a*x.lim^2+b*y.lim^2+c*z.lim^2))] with r hr e
    exact (mul_eq_zero.mp (hr e)).resolve_left (by norm_num)
  obtain ⟨r,hr⟩ := ok.exists
  refine ⟨r,fun j => ?_⟩
  have mem (u : Digits) : u.step j∈T := Finset.mem_Icc.mpr (abs_le.mp (u.short j))
  exact hr _ (mem x) _ (mem y) _ (mem z)

/-- For fixed digit sequences, there is just one finite test precision,
independent of the target and of the omitted levels. -/
theorem one_threshold (x y z : Digits) :
    ∃ r : ℕ, ∀ (n : ℤ) (C M : ℕ) (S : Set ℕ), Gap S C →
      (∀ j ≥ M, j∉S → (2:ℤ)^(j+r) ∣ x.val j^3+y.val j^3+z.val j^3-n) →
      Represented n := by
  obtain ⟨r,hr⟩ := threshold x y z
  refine ⟨r,?_⟩
  intro n C M S g acc
  have eq : x.point^3+y.point^3+z.point^3=n := by
    suffices h : x.lim^3+y.lim^3+z.lim^3=n by
      have e := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) h
      simpa [Digits.point] using e
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    obtain ⟨j,hj,ok⟩ := g.outside (max k M)
    obtain ⟨hk,hm⟩ := max_le_iff.mp hj
    have d : (2:ℤ)^k ∣ x.val j^3+y.val j^3+z.val j^3-n :=
      (pow_dvd_pow _ (by omega : k≤j+r)).trans (acc j hm ok)
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^k)).mpr (by simpa using d)
    simp only [map_add,map_pow,map_intCast,x.read hk,y.read hk,z.read hk]
    push_cast at e
    exact sub_eq_zero.mp e
  apply sparse_tail (M:=max M r) g eq
  intro j hj sj sk
  obtain ⟨hm,hk⟩ := max_le_iff.mp hj
  have d := acc (j+1) (by omega) sk
  rw [x.next,y.next,z.next] at d
  have dvd := tangent_dvd _ _ _ _ _ _ n hk (acc j hm sj) d
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^r)).mpr (by simpa using dvd)
  apply hr j
  simp only [map_mul,map_add,map_pow,map_intCast,map_ofNat,x.read hk,y.read hk,z.read hk]
  push_cast at e
  exact e

theorem exact_iff_sparse (n : ℤ) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔
    ∃ x y z : Short, ∀ r : ℕ, ∃ (S : Set ℕ) (C M : ℕ), Gap S C ∧
      ∀ j ≥ M, j∉S → Precise n x y z j r := by
  constructor
  · intro h
    obtain ⟨x,y,z,acc⟩ := (exact_iff_short n).mp h
    refine ⟨x,y,z,fun r => ?_⟩
    obtain ⟨M,hd⟩ := acc r
    exact ⟨∅,1,M,⟨le_rfl,by simp⟩,fun j hj _ => hd j hj⟩
  · rintro ⟨x,y,z,h⟩
    obtain ⟨r,hr⟩ := one_threshold x.toDigits y.toDigits z.toDigits
    obtain ⟨S,C,M,g,acc⟩ := h r
    obtain ⟨a,b,c,e⟩ := hr n C M S g acc
    exact ⟨a,b,c,e.symm⟩

#print axioms one_threshold
#print axioms exact_iff_sparse
end ThreeCubesResearch.XS.Sparse
