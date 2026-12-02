import HBMTranslatedFareyCluster

/-! Count the reduced 3-dimensional fractions in each half-open cube of the
uniform S-grid. A cube has the same multiplicity bound as a neighborhood of
any one of its points, including cubes abutting the edge of the torus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedFareyGrid
open Finset HBMTranslatedFareyCluster HBMTranslatedFareyPairs

def bin (S r a : ℕ) := S*a/r

theorem det_bound {S r a q b : ℕ} (sp : 0<S) (rp : 0<r) (qp : 0<q)
    (e : bin S r a=bin S q b) : (det r a q b).natAbs≤r*q/S := by
  let u := S*a%r
  let v := S*b%q
  have hu : u<r := Nat.mod_lt _ rp
  have hv : v<q := Nat.mod_lt _ qp
  have eu : S*a=u+r*bin S r a := (Nat.mod_add_div ..).symm
  have ev : S*b=v+q*bin S r a := by rw [e];exact (Nat.mod_add_div (S*b) q).symm
  have eu' : (S:ℤ)*a=u+(r:ℤ)*bin S r a := by exact_mod_cast eu
  have ev' : (S:ℤ)*b=v+(q:ℤ)*bin S r a := by exact_mod_cast ev
  have id : (S:ℤ)*det r a q b = (q:ℤ)*u-(r:ℤ)*v := by
    unfold det
    linear_combination (q:ℤ)*eu'-(r:ℤ)*ev'
  have hu' : (q:ℤ)*u≤r*q := by exact_mod_cast (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left q hu.le : q*u≤r*q)
  have hv' : (r:ℤ)*v≤r*q := by exact_mod_cast Nat.mul_le_mul_left r hv.le
  have p1 : (0:ℤ)≤(q:ℤ)*u := by positivity
  have p2 : (0:ℤ)≤(r:ℤ)*v := by positivity
  have hab : |(S:ℤ)*det r a q b|≤r*q := (abs_le.2 (by rw [id];omega))
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),← Int.natCast_natAbs] at hab
  apply (Nat.le_div_iff_mul_le sp).2
  rw [Nat.mul_comm]
  exact_mod_cast hab

def tag (S : ℕ) (w : Row) (i : Fin 3) := bin S w.1 (w.2 i)

theorem bin_card {S Q : ℕ} (sp : 0<S) (qp : 0<Q) (W : Finset Row)
    (wd : ∀ w∈W,Q≤w.1 ∧ w.1≤2*Q) (wr : ∀ w∈W,Reduced w) (g : Fin 3→ℕ) :
    (W.filter fun w => tag S w=g).card ≤
      1+18*(4*Q^2/S)*(2*(4*Q^2/S)/Q+1)^2 := by
  classical
  let C := W.filter fun w => tag S w=g
  by_cases empty : C.Nonempty
  swap
  · change C.card≤_
    simp [Finset.not_nonempty_iff_eq_empty.1 empty]
  obtain ⟨v,hv⟩ := empty
  let T := 4*Q^2/S
  have vd := wd _ (mem_filter.1 hv).1
  have vp := qp.trans_le vd.1
  have hlocal :=  cluster v vp (wr _ (mem_filter.1 hv).1) T C
    (fun w hw => (wd _ (mem_filter.1 hw).1).2.trans (Nat.mul_le_mul_left _ vd.1))
    (fun w hw => wr _ (mem_filter.1 hw).1)
    (fun w hw i => by
      have d := wd _ (mem_filter.1 hw).1
      have et := congrFun ((mem_filter.1 hv).2.trans (mem_filter.1 hw).2.symm) i
      apply (det_bound sp vp (qp.trans_le d.1) et).trans
      apply Nat.div_le_div_right
      calc
        v.1*w.1≤(2*Q)*(2*Q) := Nat.mul_le_mul vd.2 d.2
        _ = 4*Q^2 := by ring)
  apply hlocal.trans
  change 1+18*T*(2*T/v.1+1)^2 ≤ 1+18*T*(2*T/Q+1)^2
  have h : 2*T/v.1≤2*T/Q := Nat.div_le_div_left vd.1 qp
  gcongr
#print axioms bin_card
end ThreeCubesResearch.HBMTranslatedFareyGrid
