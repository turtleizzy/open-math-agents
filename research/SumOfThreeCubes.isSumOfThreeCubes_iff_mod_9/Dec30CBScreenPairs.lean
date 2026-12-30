import Dec30CBScreenCriterion

/-! Linear candidate count for the bounded test across all integral slopes. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect.Screen

open NX.Toric Turn
open scoped Classical

set_option maxHeartbeats 2500000

section Probe

variable {n k a b c : ℤ} {s : ℕ}

def largeRoot (n k b : ℤ) : ℤ :=
  let z := k^3*b
  (2*(n-b)+z+Int.sqrt (z*(z+4*(n-b))))/2

def Probe (n k b : ℤ) : Prop :=
  let c := largeRoot n k b
  k≠0 ∧ b≠0 ∧ |k|^3*b^2≤64*n^2 ∧
    (n-b-c)^2=k^3*b*c ∧ IsCoprime b c ∧ Pair n b c ∧
    ∃ s : ℕ, s< k.natAbs ∧ AtThree k s ∧
    ∃ j : ℕ, j<(width s)^2 ∧ Sound s ((turn n k)^[j] (b,c))

theorem root_choices (r : Entry n k a b c) :
    largeRoot n k b=c ∨ largeRoot n k b=c+2*a+k^3*b := by
  have t : k^3*b*(k^3*b+4*(n-b))=(2*a+k^3*b)*(2*a+k^3*b) := by
    rw [←r.level]
    linear_combination -4*r.conic
  unfold largeRoot
  dsimp only
  rw [t,Int.sqrt_eq,Int.natCast_natAbs,←r.level]
  rcases le_total 0 (2*a+k^3*b) with l|l
  · right
    rw [abs_of_nonneg l]
    omega
  left
  rw [abs_of_nonpos l]
  omega

theorem larger (r : Entry n k a b c) (p : Pair n b c) (v : Visible n k s (b,c)) :
    let C := largeRoot n k b
    (n-b-C)^2=k^3*b*C ∧ IsCoprime b C ∧ Pair n b C ∧ Visible n k s (b,C) := by
  dsimp only
  rcases root_choices r with h|h
  · rw [h,show n-b-c=a by linear_combination -r.level]
    exact ⟨r.conic,r.cop,p,v⟩
  have j := v.next
  rw [turn_eq r] at j
  rw [h,show n-b-(c+2*a+k^3*b)= -a-k^3*b by linear_combination -r.level]
  exact ⟨r.flip.conic,r.flip.cop,p.flip r,j.swap⟩

theorem Pass.probe (p : Pass n k) (u : |n|≠1) : ∃ b, Probe n k b := by
  obtain ⟨i,-,s,y,w,a,b,c,h,-,-,o,f,g,q,r,l,-,t⟩ := p
  have z : Entry n k a b c := ⟨f,g,primitive q⟩
  obtain ⟨e,j,v,x⟩ := larger z r (s:=s) ⟨l,t⟩
  refine ⟨b,i,z.ne u,?_,e,j,v,s,y,w,x.bound⟩
  calc
    _ = |k|^3*|b| *|b| := by rw [mul_assoc,←sq,sq_abs]
    _ ≤ |k|^3*|b| *|c| := mul_le_mul_of_nonneg_left o (by positivity)
    _ = |a|^2 := by rw [←abs_pow,←abs_mul,←abs_mul,←g,abs_pow]
    _ ≤ (8*|n|)^2 := pow_le_pow_left₀ (abs_nonneg _) h _
    _ = 64*n^2 := by rw [mul_pow,sq_abs];ring

theorem Probe.start (p : Probe n k b) (u : |n|≠1) : Start n k := by
  obtain ⟨i,-,-,g,q,r,s,-,-,l,-,t⟩ := p
  let c := largeRoot n k b
  have e : Entry n k (n-b-c) b c := ⟨by ring,g,primitive q⟩
  obtain ⟨A,w,v⟩ := r.iterate e l
  obtain ⟨d,p,j,f⟩ := existence w i u
  exact ⟨A,_,_,d,p,w.prim,j,f,from_pair p w v t.1.lift t.2.lift i u⟩

theorem iff_probe (u : |n|≠1) : Start n k ↔ ∃ b, Probe n k b :=
  ⟨fun p => (p.pass u).probe u,fun ⟨_,p⟩ => p.start u⟩

theorem Probe.grid (p : Probe n k b) (z : n≠0) (u : |n|≠1) : Dense n :=
  ((p.start u).pass u).grid z u

#print Probe
#print axioms iff_probe
#print axioms Probe.grid

end Probe

section Count

open Finset

def cut (N j : ℕ) := Nat.sqrt (64*N^2/j^3)

def choices (N j : ℕ) : Finset (ℤ×ℤ) :=
  (Icc 1 (cut N j) ×ˢ (univ : Finset (Bool×Bool))).image
    (fun v => (signed v.2.1 j,signed v.2.2 v.1))

def candidates (n : ℤ) := (Icc 1 (8*n.natAbs)).biUnion (choices n.natAbs)

variable {n k b : ℤ}

theorem Probe.mem (p : Probe n k b) : (k,b)∈candidates n := by
  obtain ⟨i,v,l,-⟩ := p
  have K := Int.natAbs_pos.mpr i
  have B := Int.natAbs_pos.mpr v
  have j : k.natAbs^3*b.natAbs^2≤64*n.natAbs^2 := by
    have q : (k.natAbs:ℤ)^3*(b.natAbs:ℤ)^2≤64*(n.natAbs:ℤ)^2 := by
      rw [Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
      exact l
    exact_mod_cast q
  have y : k.natAbs≤8*n.natAbs := by
    have u := (Nat.pow_le_pow_right K (by decide : 2≤3)).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos B 2)).trans j)
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
      (by rw [mul_pow,show (8:ℕ)^2=64 by decide];exact u)
  have x : b.natAbs≤cut n.natAbs k.natAbs := Nat.le_sqrt.mpr
    ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [←sq,mul_comm];exact j))
  obtain ⟨z,f⟩ := signed_exists k
  obtain ⟨w,g⟩ := signed_exists b
  exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨K,y⟩,mem_image.mpr
    ⟨(b.natAbs,z,w),mem_product.mpr ⟨mem_Icc.mpr ⟨B,x⟩,mem_univ _⟩,Prod.ext f g⟩⟩

theorem cut_bound (N j : ℕ) (h : 0<j) :
    (cut N j:ℝ)≤ 8*N*(j:ℝ)^(-(3/2:ℝ)) := by
  have e : ((j:ℝ)^(3/2:ℝ))^2=(j:ℝ)^3 := by
    rw [←Real.rpow_mul_natCast (by positivity),show (3/2:ℝ)*((2:ℕ):ℝ)=((3:ℕ):ℝ)
      by norm_num,Real.rpow_natCast]
  have h : cut N j ^2*j^3≤64*N^2 := by
    rw [sq]
    exact (Nat.mul_le_mul_right (j^3) (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow,e,mul_pow,show (8:ℝ)^2=64 by norm_num]
  exact_mod_cast h

def cost := 32 * ∑' j : ℕ, (j:ℝ)^(-(3/2:ℝ))

theorem candidates_bound (n : ℤ) : ((candidates n).card:ℝ) ≤ cost*(n.natAbs:ℝ) := by
  let U := Icc 1 (8*n.natAbs)
  have t (j : ℕ) : (choices n.natAbs j).card ≤ 4*cut n.natAbs j := by
    apply card_image_le.trans
    simp [Nat.card_Icc,mul_comm]
  have s := Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ)< -1)
  calc
    _ ≤ ∑ j ∈ U, ((choices n.natAbs j).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ j ∈ U, (32*(n.natAbs:ℝ))*(j:ℝ)^(-(3/2:ℝ)) := by
      refine sum_le_sum ?_
      intro j i
      have a : ((choices n.natAbs j).card:ℝ) ≤ 4*(cut n.natAbs j:ℝ) := by exact_mod_cast t j
      have b := cut_bound n.natAbs j (mem_Icc.mp i).1
      linarith only [a,b]
    _ ≤ _ := by
      rw [←mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (s.sum_le_tsum U (fun _ _ => by positivity))
        (by positivity))
      unfold cost
      exact le_of_eq (by ring)

theorem exhaustive (u : |n|≠1) :
    (∃ k : ℤ, Start n k) ↔ ∃ p ∈ candidates n, Probe n p.1 p.2 := by
  constructor
  · rintro ⟨k,p⟩
    obtain ⟨b,m⟩ := (iff_probe u).mp p
    exact ⟨(k,b),m.mem,m⟩
  rintro ⟨p,-,y⟩
  exact ⟨p.1,y.start u⟩

#print axioms candidates_bound
#print axioms exhaustive

end Count

end ThreeCubesResearch.Bridge.Reflect.Screen
end
