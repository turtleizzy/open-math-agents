import Dec29FXMeshEndpoint
import Dec29BlockCancel

/-! At least eight common rational anchors force an integral point. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS MeshContact

variable {T : ℕ → Vec} {S : Finset ℕ} {A v w N U Y : Vec}
  {M B H J L q p : ℕ} {n D g C z K d : ℤ}

theorem above (hp : p.Prime) (K : ℤ) : ∃ e : ℕ, K < (p : ℤ)^e := by
  have h : K.natAbs < p ^ K.natAbs :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  refine ⟨K.natAbs,(le_abs_self K).trans_lt ?_⟩
  simpa using (show (K.natAbs : ℤ) < (p : ℤ)^K.natAbs from by exact_mod_cast h)

theorem AtPrime.cancel (a : AtPrime T p (d*D) (d • A))
    (f : Family n C T) (hp : p.Prime) (hd : d ≠ 0) :
    AtPrime T p D A := by
  intro k i
  obtain ⟨e,large⟩ := above hp |d|
  have m := a (e+k) i
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sub] at m
  have small : |d| * (p : ℤ)^k < (p : ℤ)^(e+k) := by
    rw [pow_add]
    exact mul_lt_mul_of_pos_right large (pow_pos (by exact_mod_cast hp.pos) _)
  have c := Block.cancel hp m hd small
  have diff := f.compat _ _ (pow_pos hp.pos k) (pow_pos hp.pos (e+k))
    (pow_dvd_pow p (Nat.le_add_left k e)) i
  rw [Nat.cast_pow] at diff
  convert dvd_add c (dvd_mul_of_dvd_right diff D) using 1 <;> try rfl
  ring

theorem minimal_centre (f : Family n C T) (ps : PrimeSet S n M)
    (ne : S.Nonempty) (nd : D ≠ 0) (a : ∀ p ∈ S, AtPrime T p D A) :
    ∃ d V, Centre T S n d V := by
  classical
  let good := fun m : ℕ => 0 < m ∧ ∃ V, ∀ p ∈ S, AtPrime T p (m : ℤ) V
  have any : ∃ m, good m := by
    refine ⟨D.natAbs,Int.natAbs_pos.mpr nd,?_⟩
    rcases lt_or_gt_of_ne nd with h | h
    · refine ⟨-A,?_⟩
      intro p sp k i
      rw [Int.natCast_natAbs,abs_of_neg h,Pi.neg_apply,neg_mul]
      convert dvd_neg.mpr (a p sp k i) using 1 <;> try rfl
      ring
    · refine ⟨A,?_⟩
      rw [Int.natCast_natAbs,abs_of_pos h]
      exact a
  let m := Nat.find any
  obtain ⟨pm,V,matchV⟩ : good m := Nat.find_spec any
  obtain ⟨p,sp⟩ := ne
  refine ⟨m,V,cube_of_anchor (matchV p sp) f (ps p sp).1,by exact_mod_cast pm,?_,matchV⟩
  intro r hr div
  by_contra! all
  obtain ⟨b,be⟩ := Int.ofNat_dvd.mp div
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro eq; simp [eq] at be; omega)
  choose X hX using all
  have eq : V = (r : ℤ) • X := funext hX
  have smaller : good b := by
    refine ⟨bp,X,?_⟩
    intro q sq
    have z := matchV q sq
    rw [eq,be,Nat.cast_mul] at z
    exact z.cancel f (ps q sq).1 (by exact_mod_cast hr.ne_zero)
  have lo : m ≤ b := Nat.find_min' any smaller
  have lt : b < m := by
    rw [be]
    exact (one_mul b).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hr.one_lt bp)
  exact lt.not_ge lo

theorem barrier (f : Family n (factor n M) T)
    (c : Centre T S n D A) (ps : PrimeSet S n M) (many : 8 ≤ S.card)
    (hn : ¬Represented n) (hp : p.Prime) (pd : (p : ℤ) ∣ D)
    {i : Fin 3} (unit : ¬(p : ℤ) ∣ A i) :
    False := by
  have hn0 := nz_of_absent hn
  obtain ⟨g,N,U,H,a⟩ := getNormal (A := A) (by
    intro hz
    apply unit
    simp [hz])
  obtain ⟨J,size⟩ := f.size
  obtain ⟨K,ak⟩ := max_size A
  obtain ⟨h,above_all⟩ := above hp
    (max (J : ℤ) (max (3*(K + |D| * M^3*H^2)*H) ((H:ℤ)*Block.coeff A i ^ 2)))
  let B := p^h
  have large : J ≤ B := by
    have t : (J:ℤ) < (p:ℤ)^h := (le_max_left _ _).trans_lt above_all
    exact (show J < p^h by exact_mod_cast t).le
  have huge : 3*(K + |D| * M^3*H^2)*H < (B:ℤ) := by
    rw [show (B:ℤ) = (p:ℤ)^h by simp [B]]
    exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt above_all
  have extra : (H:ℤ)*Block.coeff A i ^ 2 < (B:ℤ) := by
    rw [show (B:ℤ) = (p:ℤ)^h by simp [B]]
    exact (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt above_all
  have pb : 0 < B := pow_pos hp.pos h
  obtain ⟨s,ss⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let L := s^atExp (B*H^3) (ps s ss).1
  let X := T (B*L)
  let W := A - D • X
  have px : 0 < B*L := Nat.mul_pos pb (pow_pos (ps s ss).1.pos _)
  have valX : (p:ℤ)^h ∣ cube X - n := by
    have t := f.value_down px (dvd_mul_right B L)
    change ((p^h : ℕ) : ℤ)^2 ∣ cube X - n at t
    rw [Nat.cast_pow] at t
    exact (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans t
  have nx : ¬(p:ℤ) ∣ W i := by
    intro dvd
    exact unit ((dvd_sub_left (dvd_mul_of_dvd_left pd (X i))).mp dvd)
  have endpoint (Y : Vec) (sy : ∀ l, |Y l| ≤ (B:ℤ)*H)
      (kill : ∀ v, Step T S B H M v → dot v Y = 0) :
      dot W Y = 0 :=
    endpoint_value f c ps many hn0 size large pb a.pos ak huge ss sy kill
  have data (v : Vec) (sv : Step T S B H M v) :
      Short B H n v ∧ dot v N = 0 ∧ (p:ℤ)^h ∣ 3*polar v X := by
    obtain ⟨s,d,t⟩ := sv.info f c a ps hn0 size large pb
    refine ⟨s,d,?_⟩
    have r := t _ px (dvd_mul_right _ _)
    change ((p^h:ℕ):ℤ) ∣ _ at r
    rw [Nat.cast_pow] at r
    exact r
  have wpolar : polar W A = 0 := by
    have div := endpoint N (fun l => (a.bound l).trans (le_mul_of_one_le_left
      (Nat.cast_nonneg _) (by exact_mod_cast pb))) fun v sv => (data v sv).2.1
    rw [polar_as_dot,a.data,dot_scale,div,mul_zero]
  have t : polar X A = n*D^2 := by
    apply mul_left_cancel₀ c.pos.ne'
    have z : polar (A-D • X) A = 0 := wpolar
    have e := c.value
    simp only [polar,cube,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e z ⊢
    linear_combination e-z
  have active : ∃ v, Step T S B H M v ∧ v ≠ 0 := by
    by_contra! zero
    have t' := endpoint (fun k => if k=i then 1 else 0)
      (by
        intro k
        have s : (1:ℤ) ≤ (B:ℤ)*H := by exact_mod_cast Nat.mul_pos pb a.pos
        split
        · rw [_root_.abs_one]; exact s
        · rw [abs_zero]; exact le_trans (by decide : (0:ℤ) ≤ 1) s)
      (by intro v sv; simp [zero v sv,dot])
    rw [coordinate_test] at t'
    exact nx (t'.symm ▸ dvd_zero _)
  obtain ⟨v,sv,nv⟩ := active
  obtain ⟨hv,dv,tv⟩ := data v sv
  have par (w : Vec) (sw : Step T S B H M w) : cross v w = 0 := by
    obtain ⟨hw,dw,tw⟩ := data w sw
    obtain ⟨R,av,aw,ar⟩ := hv.common hw
    obtain ⟨j,hj⟩ := a.sharp
    apply no_independent (j := j) hn0 hp pd unit a.unit a.data t valX tv tw dv dw av aw
    rw [hj, ← Nat.cast_pow]
    exact short_pair hn0 pb a.pos ar
  have line : cross v W = 0 := by
    ext j
    let Y := cross (fun k => if k=j then (1:ℤ) else 0) v
    have s : ∀ l, |Y l| ≤ (B : ℤ)*H :=
      fun l => cross_test_bound j l (fun m => short_linear hn0 (hv m))
    have e := endpoint Y s (by
      intro w sw
      unfold Y
      rw [cross_test,par w sw]
      rfl)
    unfold Y at e
    rw [cross_test] at e
    exact e
  obtain ⟨R,vr,sr⟩ := hv.uniform
  apply no_parallel hn c.pos.ne' hp pd unit c.value valX (show W=A-D • X from rfl)
    wpolar tv vr nv line
  rw [← Nat.cast_pow]
  exact short_line hn0 pb sr extra

/-- A rational triple occurring at all powers of eight distinct primes
must give existence of an integer solution under the all-moduli bound. -/
theorem anchor_recovery (f : Family n (factor n M) T)
    (ps : PrimeSet S n M) (many : 8 ≤ S.card) (nd : D ≠ 0)
    (a : ∀ p ∈ S, AtPrime T p D A) : Represented n := by
  obtain ⟨d,V,c⟩ := minimal_centre f ps (Finset.card_pos.mp (by omega)) nd a
  by_contra hn
  have q : d.natAbs ≠ 1 := by
    intro h
    have dp := c.pos
    have e : d = 1 := by omega
    refine hn ⟨V 0,V 1,V 2,?_⟩
    simpa [e,cube] using c.value
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd q
  have pd := Int.natCast_dvd.mpr dv
  obtain ⟨i,unit⟩ := c.minimal p hp pd
  exact barrier f c ps many hn hp pd unit

#print axioms AtPrime.cancel
#print axioms minimal_centre
#print axioms barrier
#print axioms anchor_recovery

end ThreeCubesResearch.MeshSharp
