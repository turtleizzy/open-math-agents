import Dec30LBEnd

/-! After the last matching power of a prime the shortest multiple on a ray is explicit. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

theorem content (f : Profile M P) (e : 0 < q) (h : r.Prime) (w : along P q W)
    (l : ¬ along P (q*r) W) (g : along P (q*r^k) (a • W)) : (r:ℤ)^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have d : q*r ∣ q*r^(k+1) := Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by omega))
    have v : (r:ℤ) ∣ a := by
      by_contra c
      have cp := h.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr c)
      exact l (cancel f (along.descend f g d (Nat.mul_pos e (pow_pos h.pos _))) w e h.pos
        (by simpa [Int.isCoprime_iff_nat_coprime] using cp))
    obtain ⟨a,rfl⟩ := v
    rw [pow_succ,←mul_assoc,mul_smul] at g
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih (lowered f g h.pos (Nat.mul_pos e (pow_pos h.pos _))))

theorem shortest (f : Profile M P) (e : 0 < q) (h : r.Prime) (w : along P q W)
    (z : indivisible W) (l : ¬ along P (q*r) W) (v : along P (q*r^k) V) (ne : V ≠ 0)
    (p : cross V (((r^k:ℕ):ℤ) • W) = 0) :
    sz (((r^k:ℕ):ℤ) • W) ≤ sz V := by
  have ca : cross V W = 0 := by
    rw [show cross V (((r^k:ℕ):ℤ) • W) = ((r^k:ℕ):ℤ) • cross V W by
      ext i; fin_cases i <;> simp [cross] <;> ring] at p
    have rp := h.pos
    ext i
    have t := congrFun p i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at *
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  obtain ⟨T,t⟩ := z
  have g := MeshContact.primitive_multiple t ca
  have d := content f e h w l (a:=dot T V) (k:=k) (by rw [←g];exact v)
  have o : dot T V ≠ 0 := by intro r;rw [r,zero_smul] at g;exact ne g
  have a := Int.le_of_dvd (abs_pos.mpr o) ((dvd_abs ..).mpr d)
  have k0 := congrArg sz g
  rw [sc_sz] at k0
  rw [k0,sc_sz,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right a (sz_nonneg _)

#print axioms shortest

end
end ThreeCubesResearch.LB
