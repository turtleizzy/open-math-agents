import Dec31FRRecover
import Dec29SevenResonance
import Dec29FXMeshLevel

/-! Three small hits at one modulus force the exact affine plane at
a larger modulus. The two displacement directions may change. -/
namespace ThreeCubesResearch.FR

open Stride XS FX.Mesh
set_option maxHeartbeats 900000

structure Patch (n H : ℤ) (q : ℕ) (X U V : Vec) : Prop where
  pos : 0 < q
  bound : sz X ≤ 2*q*H
  left : sz U ≤ H
  right : sz V ≤ H
  span : cross U V ≠ 0
  base : (q:ℤ)^2 ∣ cube X - n
  shiftedL : (q:ℤ)^2 ∣ cube (X+(q:ℤ) • U) - n
  shiftedR : (q:ℤ)^2 ∣ cube (X+(q:ℤ) • V) - n

variable {q r m : ℕ} {n H R : ℤ} {X Y U V W B C : Vec}

theorem Patch.norm (s : Patch n H q X U V) :
    sz (cross U V) ≤ 2*H^2 := by
  apply FX.Mesh.bound
  exact MeshContact.cross_bound (fun i => (coord U i).trans s.left)
    (fun i => (coord V i).trans s.right)

theorem Patch.polarization (s : Patch n H q X U V) :
    Seven.parallel q ((3*n) • cross U V) X ∧
    ∀ i, (q:ℤ) ∣ 3*n*cross U V i - 3*dot (cross U V) X * X i^2 := by
  have a := (hit_move s.pos s.base U).mp s.shiftedL
  have b := (hit_move s.pos s.base V).mp s.shiftedR
  have c := (dvd_pow_self (q:ℤ) (by decide : (2:ℕ) ≠ 0)).trans s.base
  have e (i : Fin 3) :
      (q:ℤ) ∣ 3*n*cross U V i - 3*dot (cross U V) X * X i^2 := by
    have h := MeshContact.minor_polar X U V i
    rw [show dot X (cross U V) = dot (cross U V) X by unfold dot;ring] at h
    convert dvd_sub (dvd_add (dvd_mul_of_dvd_right a (cross X V i))
      (dvd_mul_of_dvd_right b (cross U X i))) (dvd_mul_of_dvd_right c (3*cross U V i))
      using 1 <;> try rfl
    linear_combination 3*h
  exact ⟨⟨3*dot (cross U V) X,e⟩,e⟩

theorem Patch.freeze (s : Patch n H q X U V) (nz : n ≠ 0)
    (e : congr q Y X) (y : (q:ℤ)^2 ∣ cube Y - n)
    (b : sz X ≤ R) (c : sz Y ≤ R) (d : 108*|n| * H^2*R < (q:ℤ)^2) :
    dot (cross U V) Y = dot (cross U V) X := by
  let Z := (3*n) • cross U V
  have a : sz Z ≤ 3*|n| * (2*H^2) := by
    unfold Z
    rw [sc_sz,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
    exact mul_le_mul_of_nonneg_left s.norm (by positivity)
  have h (W : Vec) (u : sz W ≤ R) : |dot Z W| ≤ 3*(3*|n| * (2*H^2))*R := by
    apply (Seven.dot_le _ _).trans
    have := sz_nonneg W
    gcongr
  have w := Seven.dot_diff s.polarization.1 e s.base y
  have v : 3*(dot Z X-dot Z Y)=0 := by
    apply Int.eq_zero_of_abs_lt_dvd w
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
    linarith only [abs_sub (dot Z X) (dot Z Y),h X b,h Y c,d]
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) nz)
  have u := (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (by decide)))
  simp only [Z,dot,Pi.smul_apply,smul_eq_mul] at u ⊢
  linear_combination -u

theorem Patch.transfer (s : Patch n H q X U V) (nz : n ≠ 0) (dr : q ∣ r) (g : 0 < r)
    (e : congr q Y X) (y : (r:ℤ)^2 ∣ cube Y - n)
    (b : sz Y ≤ 3*r*H) (d : 324*|n| * H^3*r < (q:ℤ)^2) :
    dot (cross U V) Y = dot (cross U V) X := by
  apply s.freeze nz e ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr dr) 2).trans y)
    _ b
  · linarith only [d]
  have a : 0 ≤ H := (sz_nonneg _).trans s.left
  apply s.bound.trans
  have h : (q:ℤ) ≤ r := by exact_mod_cast Nat.le_of_dvd g dr
  gcongr
  norm_num

theorem Patch.move (s : Patch n H q X U V) (t : Patch n H r Y B C)
    (nz : n ≠ 0) (dr : q ∣ r) (e : congr q Y X)
    (d : 324*|n| * H^3*r < (q:ℤ)^2) :
    dot (cross U V) Y = dot (cross U V) X ∧ cross (cross B C) (cross U V) = 0 := by
  have z : 0 ≤ H := (sz_nonneg _).trans s.left
  have a := s.transfer nz dr t.pos e t.base (t.bound.trans (by gcongr;norm_num)) d
  have f (W : Vec) (k : sz W ≤ H) (h : (r:ℤ)^2 ∣ cube (Y+(r:ℤ) • W)-n) :
      dot W (cross U V)=0 := by
    have u : congr q (Y+(r:ℤ) • W) X := by
      intro i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [add_sub_right_comm]
      exact dvd_add (e i) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dr) _)
    have b : sz (Y+(r:ℤ) • W) ≤ 3*r*H := by
      apply (add_sz _ _).trans
      rw [sc_sz,abs_of_nonneg (Int.natCast_nonneg _)]
      linarith only [t.bound,mul_le_mul_of_nonneg_left k (Int.natCast_nonneg r)]
    have w := s.transfer nz dr t.pos u h b d
    have pr : (r:ℤ) ≠ 0 := by exact_mod_cast t.pos.ne'
    apply mul_left_cancel₀ pr
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at w a ⊢
    linear_combination w-a
  refine ⟨a,?_⟩
  rw [MeshContact.cross_nested,f B t.left t.shiftedL,f C t.right t.shiftedR]
  simp

#print axioms Patch.move

end ThreeCubesResearch.FR
