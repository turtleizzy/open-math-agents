import Dec28XSTriLimit
import Dec28XSBranch

/-! Balanced ternary representatives, including those of any 3-adic integer. -/
namespace ThreeCubesResearch.XS.Tri

theorem cast_dvd {j : ℕ} {a : ℤ} : (3:ℤ_[3])^j ∣ (a:ℤ_[3]) ↔ (3:ℤ)^j∣a := by
  simpa using PadicInt.pow_p_dvd_int_iff (p:=3) j a

theorem Ternary.error (x : Ternary) (j : ℕ) :
    (3:ℤ_[3])^j∣x.lim-(x.val j:ℤ_[3]) := by
  rw [← Ideal.mem_span_singleton]
  have e : x.lim-(x.val j:ℤ_[3])∈RingHom.ker (PadicInt.toZModPow j) := by
    rw [RingHom.mem_ker,map_sub,map_intCast,x.read le_rfl,sub_self]
  rw [PadicInt.ker_toZModPow] at e
  simpa using e

theorem centered_unique {j : ℕ} {a b : ℤ} (ha : 2*|a|<3^j) (hb : 2*|b|<3^j)
    (h : (3:ℤ_[3])^j ∣ (a:ℤ_[3])-b) : a=b := by
  have d : (3:ℤ)^j∣a-b := cast_dvd.mp (by push_cast; exact h)
  exact sub_eq_zero.mp (Exchange.divisibility d ((abs_sub _ _).trans_lt (by omega)))

theorem center_exists (x : ℤ_[3]) (j : ℕ) :
    ∃ a : ℤ, 2*|a|<3^j ∧ (3:ℤ_[3])^j∣x-a := by
  let b : ℤ := x.appr j
  obtain ⟨s,e⟩ := Branch.center_spec b (pow_pos (by decide : (0:ℤ)<3) j)
  refine ⟨Branch.center b (3^j),?_,?_⟩
  · obtain ⟨t,ht⟩ : Odd ((3:ℤ)^j) := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
    omega
  · have p : (3:ℤ_[3])^j ∣ x-(b:ℤ_[3]) := by
      have h := PadicInt.appr_spec j x
      rw [Ideal.mem_span_singleton] at h
      simpa [b] using h
    have q := cast_dvd.mpr e.dvd
    rw [Int.cast_sub] at q
    simpa using dvd_add p q

theorem ternary_increment {a b : ℤ} {j : ℕ} (ba : 2*|a|<3^j) (bb : 2*|b|<3^(j+1))
    (d : (3:ℤ)^j∣b-a) : ∃ v : ℤ, |v|≤1 ∧ b=a+3^j*v := by
  obtain ⟨v,hv⟩ := d
  have u : |b-a|<3^j*2 := by
    rw [pow_succ] at bb
    exact (abs_sub _ _).trans_lt (by omega)
  rw [hv,abs_mul,abs_of_pos (pow_pos (by decide : (0:ℤ)<3) _)] at u
  have := lt_of_mul_lt_mul_left u (pow_nonneg (by decide : (0:ℤ)≤3) j)
  exact ⟨v,by omega,by omega⟩

theorem exists_digits (x : ℤ_[3]) :
    ∃ d : Ternary, ∀ j, (3:ℤ_[3])^j∣x-(d.val j:ℤ_[3]) := by
  choose a b e using center_exists x
  have step (j : ℕ) : ∃ v : ℤ, |v|≤1 ∧ a (j+1)=a j+3^j*v := by
    apply ternary_increment (b j) (b (j+1))
    apply cast_dvd.mp
    have f := dvd_sub (e j) ((pow_dvd_pow (3:ℤ_[3]) (Nat.le_succ j)).trans (e (j+1)))
    simpa using f
  choose t h g using step
  exact ⟨⟨a,t,h,b,g⟩,e⟩

noncomputable def digits (x : ℤ_[3]) := (exists_digits x).choose

theorem digits_error (x : ℤ_[3]) (j : ℕ) :
    (3:ℤ_[3])^j∣x-((digits x).val j:ℤ_[3]) :=
  (exists_digits x).choose_spec j

theorem digits_limit (x : ℤ_[3]) : (digits x).lim=x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro j
  have d := digits_error x j
  rw [←Ideal.mem_span_singleton] at d
  have m : x-((digits x).val j:ℤ_[3])∈RingHom.ker (PadicInt.toZModPow j) := by
    rw [PadicInt.ker_toZModPow]
    simpa using d
  rw [RingHom.mem_ker,map_sub,map_intCast,sub_eq_zero] at m
  exact ((digits x).read le_rfl).trans m.symm

theorem Ternary.val_eq (x : Ternary) {j : ℕ} {a : ℤ} (ha : 2*|a|<3^j)
    (h : (3:ℤ_[3])^j∣x.lim-(a:ℤ_[3])) : x.val j=a := by
  apply centered_unique (x.centered j) ha
  simpa using dvd_sub h (x.error j)

theorem Ternary.is_int (x : Ternary) {j : ℕ} {a : ℤ} (ha : 2*|a|<3^j)
    (h : x.lim=a) : x.val j=a :=
  x.val_eq ha (by rw [h,sub_self]; exact dvd_zero _)

theorem eventually_fixed (a : ℤ) : ∃ M : ℕ, ∀ j≥M, (digits a).val j=a := by
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (2*|a|) (by decide : (1:ℤ)<3)
  exact ⟨M,fun j hj => (digits a).is_int
    (hM.trans_le (pow_le_pow_right₀ (by decide) hj)) (digits_limit _)⟩

#print axioms digits_limit
#print axioms eventually_fixed
end ThreeCubesResearch.XS.Tri
