import Dec30QCKitLift
import Dec26MAHallField

/-! Only three labels are needed per prime on units. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {p m a b d t : ℕ}

def tone3 (x : ZMod 9) : Fin 3 := if x^2=1 then 0 else if x^2=4 then 1 else 2

theorem at_three (h : (d:ZMod 9)^2 = 1) : Local (d:ℤ) 3 := by
  have l : ∀ y : ZMod 9, y^2=1 → y=1 ∨ y= -1 := by decide
  rcases l d h with e|e
  · refine ⟨1,by norm_num,?_⟩
    change ((9:ℕ):ℤ) ∣ 1^3 - (d:ℤ)
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [e]
  · refine ⟨-1,by norm_num,?_⟩
    change ((9:ℕ):ℤ) ∣ (-1)^3 - (d:ℤ)
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [e]

theorem at_three_label (ha : ¬3∣a) (hb : ¬3∣b) (ht : ¬3∣t)
    (h : tone3 a=tone3 b) (e : a*b^2=d*t^3) : Local (d:ℤ) 3 := by
  have six {u : ℕ} (hu : ¬3∣u) : (u:ZMod 9)^6=1 := by
    have cop : u.Coprime 9 := (Nat.prime_three.coprime_iff_not_dvd.mpr hu).symm.pow_right 2
    have m := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient cop)
    simpa [show Nat.totient 9=6 by decide] using m
  have eq : ∀ x y : ZMod 9, x^6=1 → y^6=1 → tone3 x=tone3 y → x^2=y^2 := by decide
  have k : (a:ZMod 9)*(b:ZMod 9)^2 = (d:ZMod 9)*(t:ZMod 9)^3 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod 9) e
  apply at_three
  calc
    _ = ((d:ZMod 9)*(t:ZMod 9)^3)^2 := by
      rw [mul_pow,←pow_mul,show 3*2=6 by decide,six ht,mul_one]
    _ = (b:ZMod 9)^6 := by
      rw [←k,mul_pow,eq _ _ (six ha) (six hb) h]
      ring
    _ = 1 := six hb

theorem of_root (hp : p.Prime) (ne : p ≠ 3) (hd : ¬p ∣ d)
    {u : ZMod p} (e : u^3=(d:ZMod p)) : Local (d:ℤ) p := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : u ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff ..).mp (by rw [←e,h];simp))
  refine ⟨u.val,by simpa using hu,?_⟩
  simp only [ram,if_neg ne,one_mul,zero_add,pow_one]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [e]

theorem at_inert (hp : p.Prime) (h : p%3=2) (hd : ¬p∣d) : Local (d:ℤ) p := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hd
  apply of_root hp (by omega) hd (u:=(d:ZMod p)^((2*p-1)/3))
  rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one nz]
  ring

theorem third_root [Fact p.Prime] (h : p-1=3*m) (hm : 0 < m) :
    ∃ w : ZMod p, w^2+w+1=0 := by
  have hn : ¬∀ z : (ZMod p)ˣ, z^m=1 := by
    rw [FiniteField.forall_pow_eq_one_iff,ZMod.card,h]
    exact Nat.not_dvd_of_pos_of_lt hm (by omega)
  obtain ⟨u,hu⟩ := not_forall.mp hn
  let w := (u:ZMod p)^m
  have nw : w≠1 := fun h => hu (Units.ext (by rw [Units.val_pow_eq_pow_val];exact h))
  have c : w^3=1 := by
    unfold w
    rw [←pow_mul,mul_comm m,←h,ZMod.pow_card_sub_one_eq_one (Units.ne_zero _)]
  refine ⟨w,mul_left_cancel₀ (sub_ne_zero.mpr nw) ?_⟩
  linear_combination c

def tone (w x : ZMod p) : Fin 3 := if x=1 then 0 else if x=w then 1 else 2

theorem tone_inv [Fact p.Prime] {w x : ZMod p}
    (hw : w^2+w+1=0) (hx : x^3=1) :
    ![1,w,-1-w] (tone w x) = x := by
  unfold tone
  split
  · next h => exact h.symm
  next h =>
    split
    · next f => exact f.symm
    next f =>
      change -1-w=x
      apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr f))
      linear_combination -hx+(x-1)*hw

theorem color (hp : p.Prime) :
    ∃ f : ℕ → Fin 3, ∀ a b d t : ℕ, ¬p∣a → ¬p∣b → f a=f b →
      a*b^2=d*t^3 → Local (d:ℤ) p := by
  let : Fact p.Prime := ⟨hp⟩
  have divi {a b d t : ℕ} (ha : ¬p∣a) (hb : ¬p∣b) (eq : a*b^2=d*t^3) :
      ¬p∣d ∧ ¬p∣t := by
    have e : ¬p ∣ d*t^3 := by
      rw [←eq]
      exact mt hp.dvd_mul.mp (fun h => h.elim ha (fun z => hb (hp.dvd_of_dvd_pow z)))
    exact ⟨fun h => e (dvd_mul_of_dvd_left h _),
      fun h => e (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)⟩
  by_cases ne : p=3
  · subst p
    exact ⟨fun a => tone3 a,fun _ _ _ _ ha hb h e =>
      at_three_label ha hb (divi ha hb e).2 h e⟩
  by_cases hi : p%3=2
  · exact ⟨0,fun _ _ _ _ a b _ e => at_inert hp hi (divi a b e).1⟩
  have hn : ¬3∣p := fun e => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp e).symm
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  let m := (p-1)/3
  have h : p-1=3*m := by unfold m;omega
  have hm : 0 < m := by have := hp.one_lt;omega
  obtain ⟨w,hw⟩ := third_root h hm
  have third {a : ℕ} (ha : ¬p∣a) : ((a:ZMod p)^m)^3=1 := by
    rw [←pow_mul,mul_comm m,←h,ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff ..).mp ha)]
  refine ⟨fun a => tone w ((a:ZMod p)^m),?_⟩
  intro a b d t ha hb hcol e
  obtain ⟨hd,ht⟩ := divi ha hb e
  have z := tone_inv hw (third ha)
  dsimp only at hcol
  rw [hcol,tone_inv hw (third hb)] at z
  have k : (a:ZMod p)*(b:ZMod p)^2=(d:ZMod p)*(t:ZMod p)^3 := by simpa using congrArg (Nat.cast : ℕ → ZMod p) e
  have lift : (d:ZMod p)^m=1 := by
    have eq := congrArg (· ^m) k
    rw [mul_pow,mul_pow,show ((b:ZMod p)^2)^m=((b:ZMod p)^m)^2 by ring,
      show ((t:ZMod p)^3)^m=((t:ZMod p)^m)^3 by ring] at eq
    rw [third ht,mul_one,←z,show (b:ZMod p)^m*((b:ZMod p)^m)^2=((b:ZMod p)^m)^3 by ring,
      third hb] at eq
    exact eq.symm
  obtain ⟨u,hu⟩ := MAHall.cube_of_pow h hm lift
  exact of_root hp ne hd hu

#print axioms color

end Kit

end ThreeCubesResearch.QC
