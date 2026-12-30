import Dec30QCFluxIntegral

/-! Coefficientwise integral branches, rows and scaled polynomial divisibility. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

variable {p q : ℕ → Poly}

variable {P Q : Poly} {d i j : ℕ}

def ZQ : Subring ℚ := (Int.castRingHom ℚ).range

theorem int_mem (b : ℤ) : (b:ℚ)∈ZQ := ⟨b,rfl⟩

theorem int_abs {b : ℚ} (hb : b∈ZQ) (hn : b≠0) : 1 ≤ |b| := by
  obtain ⟨n,rfl⟩ := hb
  change (n:ℚ)≠0 at hn
  change 1 ≤ |(n:ℚ)|
  have h : n≠0 := by exact_mod_cast hn
  exact_mod_cast (show 1≤|n| by have := abs_pos.mpr h; omega)

def Whole (P : Poly) := ∀ i, P.coeff i∈ZQ

theorem integral_coeff {r : S} (hr : r∈O) (i : ℕ) : coeff i r ∈ ZQ := by
  obtain ⟨n,e⟩ := coeff_O hr i
  rw [e]
  exact int_mem _

theorem coeff_val (a : ℚ) (P : Poly) (i : ℕ) :
    coeff i (val a P)=a^i*P.coeff i := by
  have e : val a = (PowerSeries.rescale a).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro u
      rw [val_C,RingHom.comp_apply,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C]
      ext i
      rw [coeff_rescale,coeff_C]
      split <;> simp_all
    rw [val_X,RingHom.comp_apply,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X,rescale_X]
  rw [e,RingHom.comp_apply,coeff_rescale,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe]

theorem val_dvd (ha : a≠0) : X^d ∣ val a P ↔ Polynomial.X^d ∣ P := by
  simp only [X_pow_dvd_iff,Polynomial.X_pow_dvd_iff,coeff_val,mul_eq_zero,
    pow_ne_zero _ ha,false_or]

theorem scale_int (h : Scale l m a) : a∈ZQ := by
  simpa [coeff_C] using integral_coeff h.int 0

theorem Whole.val_mem (h : Whole P) (ha : a∈ZQ) : val a P∈O := by
  apply of_coeff
  intro i
  rw [coeff_val]
  obtain ⟨t,e⟩ := ZQ.mul_mem (ZQ.pow_mem ha i) (h i)
  exact ⟨t,e.symm⟩

theorem Whole.divide (h : Whole (Polynomial.X^d*P)) : Whole P := by
  intro i
  simpa only [Polynomial.coeff_X_pow_mul] using h (i+d)

theorem Whole.scale {c : ℚ} (hc : c∈ZQ) (h : Whole P) :
    Whole (Polynomial.C c*P) := by
  intro i
  rw [Polynomial.coeff_C_mul]
  exact ZQ.mul_mem hc (h i)

theorem Whole.C {c : ℚ} (hc : c∈ZQ) : Whole (Polynomial.C c) := by
  intro i
  rw [Polynomial.coeff_C]
  split <;> simp [hc]

theorem Whole.mul (h : Whole P) (g : Whole Q) : Whole (P*Q) := by
  intro i
  have t := integral_coeff (O.mul_mem (h.val_mem ZQ.one_mem) (g.val_mem ZQ.one_mem)) i
  simpa only [← map_mul,coeff_val,one_pow,one_mul] using t

theorem Whole.add (h : Whole P) (g : Whole Q) : Whole (P+Q) := by
  intro i
  rw [Polynomial.coeff_add]
  exact ZQ.add_mem (h i) (g i)

theorem Whole.neg (h : Whole P) : Whole (-P) := by
  intro i
  rw [Polynomial.coeff_neg]
  exact ZQ.neg_mem (h i)

theorem Whole.pow (h : Whole P) (d : ℕ) : Whole (P^d) := by
  induction d with
  | zero => simpa using (Whole.C ZQ.one_mem)
  | succ d ih => rw [pow_succ]; exact ih.mul h

theorem Whole.X : Whole Polynomial.X := by
  intro i
  rw [Polynomial.coeff_X]
  split <;> simp

def clearRow (a : ℚ) (h j : ℕ) (P : Poly) :=
  Polynomial.C (24*a^(2*j+1+h))*P

theorem clearRow_whole (ha : a∈ZQ) (hd : P.natDegree≤d)
    (hp : 24*(C a)^(2*j+1)*val a P∈O) :
    Whole (clearRow a d j P) := by
  intro i
  rw [clearRow,Polynomial.coeff_C_mul]
  by_cases hi : d < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),mul_zero]
    exact ZQ.zero_mem
  have u := integral_coeff hp i
  rw [← map_pow,← map_ofNat C 24,← map_mul,coeff_C_mul,coeff_val] at u
  have e := ZQ.mul_mem u (ZQ.pow_mem ha (d-i))
  convert e using 1
  have hz : a^d=a^i*a^(d-i) := by rw [← pow_add,Nat.add_sub_of_le (by omega : i ≤ d)]
  rw [pow_add,hz]
  ring

theorem Jet.whole (s : Jet l m p q) (h : Scale l m a)
    (hp : Whole (p 0)) (hq : Whole (q 0))
    (dp : (p j).natDegree ≤ d) (dq : (q j).natDegree ≤ d) :
    Whole (clearRow a d j (p j)) ∧ Whole (clearRow a d j (q j)) := by
  have hi := scale_int h
  obtain ⟨hn,hm⟩ := s.integral h (hp.val_mem hi) (hq.val_mem hi) j
  exact ⟨clearRow_whole hi dp hn,clearRow_whole hi dq hm⟩

#print axioms coeff_val
#print axioms val_dvd
#print axioms Jet.whole

end
end Flux

end ThreeCubesResearch.QC
