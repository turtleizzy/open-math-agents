import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Small-modulus and prime-divisor obstructions on a binomial
Thue coefficient for the target 114. -/

namespace ThreeCubesResearch.ResidualSieve

def forbidden : List ℕ := [7, 13, 31, 37, 43, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 193, 223, 241, 271, 277, 283, 331, 337, 349, 373, 379, 397, 433, 439, 463, 487, 499, 541, 571, 577, 601, 607, 613, 631, 643, 661, 691, 727, 733, 751, 769, 811, 823, 853, 859, 877, 883, 907, 919, 937, 967, 997]

def noRoot (q : ℕ) := decide (0<q) &&
  (List.range q).all fun j => decide (j^3%q≠114%q)

private theorem noRoots : forbidden.all noRoot=true := by decide +kernel

def mod19 (m : ℕ) := [0,1,7,8,11,12,18].contains (m%19)
def mod27 (m : ℕ) := [2,4,5,6,7,11,13,14,16,20,21,22,23,25].contains (m%27)
def possible (m : ℕ) := mod19 m && mod27 m && decide (m%4≠0) &&
  forbidden.all fun q => decide (m%q≠0)

private theorem table19 : ∀ m z u : ZMod 19, z^3+m*u^3=114 → (z≠0 ∨ u≠0) →
    mod19 m.val=true := by decide +kernel
private theorem table27 : ∀ m z u : ZMod 27, z^3+m*u^3=114 →
    mod27 m.val=true := by decide +kernel
private theorem table4 : ∀ m z u : ZMod 4, z^3+m*u^3=114 →
    m.val%4≠0 := by decide +kernel

theorem necessary {m : ℕ} {z u : ℤ} (eqn : z^3+(m:ℤ)*u^3=114) : possible m=true := by
  have red (q : ℕ) : (z:ZMod q)^3+(m:ZMod q)*(u:ZMod q)^3=114 := by
    exact_mod_cast congrArg (fun t : ℤ => (t:ZMod q)) eqn
  have prim : (z:ZMod 19)≠0 ∨ (u:ZMod 19)≠0 := by
    by_contra! bad
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 19).mp bad.1
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 19).mp bad.2
    have impossible : (19:ℤ)^3∣114 := ⟨a^3+(m:ℤ)*b^3,by rw [ha,hb] at eqn; linear_combination -eqn⟩
    exact (by decide : ¬(19:ℤ)^3∣114) impossible
  have c19 := table19 _ _ _ (red 19) prim
  have c27 := table27 _ _ _ (red 27)
  have c4 := table4 _ _ _ (red 4)
  simp only [ZMod.val_natCast,Nat.mod_mod] at c4
  simp only [mod19,ZMod.val_natCast,Nat.mod_mod] at c19
  simp only [mod27,ZMod.val_natCast,Nat.mod_mod] at c27
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨c19,c27⟩,c4⟩,List.all_eq_true.mpr ?_⟩
  intro q inlist
  apply decide_eq_true
  intro dv
  have hq := List.all_eq_true.mp noRoots q inlist
  simp only [noRoot,Bool.and_eq_true,decide_eq_true_eq] at hq
  have : NeZero q := ⟨by omega⟩
  have hm : (m:ZMod q)=0 := (ZMod.natCast_eq_zero_iff m q).2 (Nat.dvd_of_mod_eq_zero dv)
  have zc := red q
  rw [hm,zero_mul,add_zero] at zc
  let j := (z:ZMod q).val
  have mem : j∈List.range q := List.mem_range.mpr (ZMod.val_lt _)
  have miss := of_decide_eq_true (List.all_eq_true.mp hq.2 j mem)
  apply miss
  have cast : (j:ZMod q)=(z:ZMod q) := ZMod.natCast_zmod_val _
  have eqcast : ((j^3:ℕ):ZMod q)=((114:ℕ):ZMod q) := by push_cast; rw [cast]; exact zc
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eqcast

end ThreeCubesResearch.ResidualSieve
