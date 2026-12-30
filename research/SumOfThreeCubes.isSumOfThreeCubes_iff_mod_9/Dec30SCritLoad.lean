import Dec30SCritCloud
import Dec30LCScale

/-! Exact catalog count at a single vertex using the common axis of the full cube. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh DyadicCount Finset

variable {q Q b : ℕ} {n H G : ℤ} {X Y : Vec} {T : ℕ → Vec}

def axis (T : ℕ → Vec) (q : ℕ) : Vec := (3:ℤ) • Grad (T q)

def shift (T : ℕ → Vec) (q : ℕ) (X : Vec) : Vec :=
  fun i => (X i-T q i)/(q:ℤ)

theorem shifted (a : LC.Hit n T q X) :
    X = T q + (q:ℤ) • shift T q X := by
  ext i
  change X i = T q i + q * ((X i-T q i)/(q:ℤ))
  rw [Int.mul_ediv_cancel' (a.residue i)]
  ring

theorem shift_sub (a : LC.Hit n T q X) (c : LC.Hit n T q Y) :
    (q:ℤ) • (shift T q X-shift T q Y) = X-Y := by
  rw [smul_sub]
  exact ((congrArg₂ (fun X Y : Vec => X-Y) (shifted a) (shifted c)).trans
    (add_sub_add_left_eq_sub _ _ _)).symm

theorem shift_tan (row : Row n T) (p : 0 < Q) (d : q ∣ Q)
    (a : LC.Hit n T q X) (c : LC.Hit n T q Y) :
    Tan (axis T Q) q (shift T q X-shift T q Y) := by
  have h := Nat.pos_of_dvd_of_pos d p
  have e : FX.Mesh.congr q (T Q) Y := by
    intro i
    simpa using dvd_sub (row.compatible q Q h p d i) (c.residue i)
  let v := shift T q X-shift T q Y
  have t : (q:ℤ) ∣ 3 * polar v Y := by
    apply (hit_move h c.target _).mp
    rw [show (q:ℤ) • v=X-Y from shift_sub a c,add_sub_cancel]
    exact a.target
  have f := dvd_mul_of_dvd_right (e.grad.pairing v) (3:ℤ)
  change (q:ℤ) ∣ dot v ((3:ℤ) • Grad (T Q))
  rw [show dot v ((3:ℤ) • Grad (T Q)) =
    3*(dot v (Grad (T Q))-dot v (Grad Y)) + 3*polar v Y by simp [dot,Grad,polar];ring]
  exact dvd_add f t

theorem tiny_size (a : LC.Tiny 0 q X) (h : 1 ≤ H) (l : (q:ℤ) ≤ H^3) :
    sz X ≤ q*H := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  simp only [LC.Tiny,mul_zero,pow_zero,one_mul] at a
  rw [mul_pow]
  exact a.trans (by rw [pow_succ (q:ℤ) 3]; gcongr)

theorem catalog_cloud (row : Row n T) (p : 0 < Q) (d : q ∣ Q)
    (h : 1 ≤ H) (l : (q:ℤ) ≤ H^3) :
    Cloud (axis T Q) q (2*H) ((LC.catalog n T q).image (shift T q)) := by
  refine ⟨by omega,?_⟩
  intro x hx y hy
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
  obtain ⟨a,u⟩ := LC.mem_catalog.mp hX
  obtain ⟨c,v⟩ := LC.mem_catalog.mp hY
  refine ⟨shift_tan row p d a c,?_⟩
  have hq : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_dvd_of_pos d p
  apply le_of_mul_le_mul_left _ hq
  rw [← abs_of_pos hq,← sc_sz,shift_sub a c,abs_of_pos hq]
  linarith [sub_sz X Y,tiny_size u h l,tiny_size v h l]

theorem catalog_count (row : Row n T) (p : 0 < Q) (d : q ∣ Q)
    (unit : UnitAt (axis T Q) Q) (pg : 0 < G) (f : ¬ Large (axis T Q) q G) :
    (#(LC.catalog n T q):ℤ) ≤ 16384*G := by
  have hq : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_dvd_of_pos d p
  obtain ⟨H,h,l,s⟩ := cube_root q hq
  have k : Set.InjOn (shift T q) ↑(LC.catalog n T q) := by
    intro X hX Y hY e
    have a := shifted (LC.mem_catalog.mp hX).1
    rw [e] at a
    exact a.trans (shifted (LC.mem_catalog.mp hY).1).symm
  rw [← card_image_of_injOn k]
  exact (catalog_cloud row p d h l).count hq pg
    (unit.down (Int.natCast_dvd_natCast.mpr d)) (by linarith) f

theorem modAt_eq (b : ℕ) (x : Bits) : modulus (b:ℤ) x = (LC.modAt b x:ℤ) := by
  simp [modulus,mult,LC.modAt,Nat.cast_prod]

#print axioms shift_tan
#print axioms catalog_count
#print axioms modAt_eq

end ThreeCubesResearch.SCrit
