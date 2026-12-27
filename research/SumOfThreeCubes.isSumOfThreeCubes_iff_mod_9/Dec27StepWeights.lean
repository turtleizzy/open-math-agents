import Dec27StepMultiplicity
import Mathlib.Tactic.Linarith

/-! Distinct orders of vanishing in a Stepanov auxiliary polynomial. -/
namespace ThreeCubesResearch.CubicStep
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {a b p m : ℕ}

theorem mult_power {f : K[X]} (hf : f≠0) (x : K) (i : ℕ) :
    rootMultiplicity x (f^i) = i * rootMultiplicity x f := by
  induction i with
  | zero =>
    rw [pow_zero,zero_mul]
    exact rootMultiplicity_eq_zero (by simp [IsRoot])
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf),ih,Nat.succ_mul]

theorem mult_le {f : K[X]} (hf : f≠0) (x : K) :
    rootMultiplicity x f ≤ f.natDegree := by
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using
    natDegree_le_of_dvd (pow_rootMultiplicity_dvd f x) hf

theorem mult_sum {ι : Type*} [Fintype ι] (x : K) (P : ι → K[X]) (c : ι → K)
    (hp : ∀ i, P i≠0) (hj : Function.Injective fun i => rootMultiplicity x (P i))
    (hc : c≠0) : ∑ i, C (c i)*P i ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hc
    funext i
    by_contra hi
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun j => rootMultiplicity x (P j)) hS
  let e := rootMultiplicity x (P i)+1
  have hd : (X-C x)^e ∣ ∑ j ∈ Finset.univ.erase i, C (c j)*P j := by
    refine Finset.dvd_sum fun j hj' => ?_
    by_cases h0 : c j=0
    · simp [h0]
    have he := hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩)
    have hne : rootMultiplicity x (P i) ≠ rootMultiplicity x (P j) :=
      fun h => (Finset.mem_erase.mp hj').1 (hj h).symm
    exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff (hp j)).mp
      (Nat.succ_le_of_lt (lt_of_le_of_ne he hne))) _
  intro hh
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hh
  have hci := mul_ne_zero (C_ne_zero.mpr (Finset.mem_filter.mp hi).2) (hp i)
  have hbad := (le_rootMultiplicity_iff hci).mpr ((dvd_add_left hd).mp (by rw [hh];exact dvd_zero _))
  rw [rootMultiplicity_mul hci,rootMultiplicity_C,zero_add] at hbad
  exact Nat.not_succ_le_self _ hbad

abbrev Slot (a b : ℕ) := Fin 3 × Fin b × Fin a

def weight (p m e : ℕ) (i : Slot a b) : ℕ :=
  i.2.2.val+p*i.2.1.val+m*i.1.val*e

private theorem mod_three {e u v i j : ℕ} (he : e≤6) (he' : ¬3∣e)
    (hi : i<3) (hj : j<3) (h : 3*u+j*e=3*v+i*e) : i=j := by
  interval_cases e <;> omega

theorem weight_inj {e : ℕ} (hm : p=3*m+1) (ha : 3*a+12<p) (he : e≤6) (he' : ¬3∣e) :
    Function.Injective (weight (a:=a) (b:=b) p m e) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ ⟨⟨l,hl⟩,⟨u,hu⟩,⟨v,hv⟩⟩ hh
  change k+p*j+m*i*e=v+p*u+m*l*e at hh
  have eq : 3*k+l*e+p*(3*j+i*e)=3*v+i*e+p*(3*u+l*e) := by
    rw [hm] at hh ⊢
    nlinarith only [hh]
  have le : l*e≤2*6 := Nat.mul_le_mul (by omega) he
  have ie : i*e≤2*6 := Nat.mul_le_mul (by omega) he
  have eq' := congrArg (fun n => n%p) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show 3*k+l*e<p by omega),
    Nat.mod_eq_of_lt (show 3*v+i*e<p by omega)] at eq'
  have hi' := mod_three he he' hi hl eq'
  subst l
  have hk' : k=v := by omega
  subst v
  have hj' : j=u := Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (by omega)
  subst u
  rfl

#print axioms mult_sum
#print axioms weight_inj
end
end ThreeCubesResearch.CubicStep
