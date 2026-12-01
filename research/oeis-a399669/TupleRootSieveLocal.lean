import Mathlib

/-! Local and interval counts for any finite set of distinct integral shifts. -/
namespace A399669.TupleSieve
open Finset

def code (T : Finset ℕ) (n : ℕ) := ∏t∈T,Nat.dist n t

def poly {R : Type*} [CommRing R] (T : Finset ℕ) (x : R) := ∏t∈T,(x-(t:R))

private theorem map_poly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (T : Finset ℕ) (x : R) : f (poly T x)=poly T (f x) := by simp [poly]

noncomputable def roots (T : Finset ℕ) (d : ℕ) := Nat.card {z : ZMod d // poly T z=0}

theorem code_divides (T : Finset ℕ) (n d : ℕ) : d∣code T n ↔ poly T (n:ZMod d)=0 := by
  have point (t : ℕ) : ((n:ℤ)-t).natAbs=Nat.dist n t := by
    rcases le_total t n with ht|ht
    · rw [←Int.natCast_sub ht,Nat.dist_eq_sub_of_le_right ht]
      simp
    · have he : (n:ℤ)-t= -((t-n:ℕ):ℤ) := by omega
      rw [he,Nat.dist_eq_sub_of_le ht]
      simp
  have he : (poly T (n:ℤ)).natAbs=code T n := by
    induction T using Finset.induction_on with
    | empty => simp [poly,code]
    | insert a T ha ih =>
      simp only [poly,code] at ih ⊢
      rw [prod_insert ha,prod_insert ha,Int.natAbs_mul,point,ih]
  rw [←he,←Int.natCast_dvd_natCast,Int.dvd_natAbs,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [poly]

theorem roots_eq_filter (T : Finset ℕ) (d : ℕ) [NeZero d] :
    roots T d=(Finset.univ.filter fun x : ZMod d => poly T x=0).card := by
  classical
  rw [roots,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem roots_mul (T : Finset ℕ) {m n : ℕ} (hc : m.Coprime n) :
    roots T (m*n)=roots T m*roots T n := by
  let e := ZMod.chineseRemainder hc
  let P (x : ZMod m) := poly T x=0
  let Q (x : ZMod n) := poly T x=0
  have he (x : ZMod (m*n)) : poly T x=0 ↔ P (e x).1 ∧ Q (e x).2 := by
    have hmap : e (poly T x)=(poly T (e x).1,poly T (e x).2) := by
      exact Prod.ext (map_poly ((RingHom.fst _ _).comp e.toRingHom) T x)
        (map_poly ((RingHom.snd _ _).comp e.toRingHom) T x)
    rw [←e.injective.eq_iff,map_zero,hmap]
    exact Prod.ext_iff
  let E := (Equiv.subtypeEquiv e.toEquiv he).trans (Equiv.subtypeProdEquivProd (p:=P) (q:=Q))
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

theorem roots_prime (T : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    roots T p=(T.image (fun t : ℕ => (t:ZMod p))).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rw [roots_eq_filter]
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,poly,Finset.prod_eq_zero_iff,mem_image,sub_eq_zero]
  exact exists_congr fun t => and_congr_right fun _ => eq_comm

theorem roots_prime_injective (T : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hi : Set.InjOn (fun t : ℕ => (t:ZMod p)) T) : roots T p=T.card := by
  rw [roots_prime T hp,Finset.card_image_of_injOn hi]

noncomputable def rho (T : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (roots T d:ℝ)/d,by simp⟩

theorem rho_mul (T : Finset ℕ) : (rho T).IsMultiplicative := by
  constructor
  · have h1 : roots T 1=1 := by
      rw [roots_eq_filter]
      have : ∀ x : ZMod 1,poly T x=0 := fun _ => Subsingleton.elim ..
      simp [this]
    simp [rho,h1]
  · intro m n hc
    change (roots T (m*n):ℝ)/((m*n:ℕ):ℝ)=_
    rw [roots_mul T hc]
    change ((roots T m*roots T n:ℕ):ℝ)/((m*n:ℕ):ℝ)=((roots T m:ℝ)/m)*((roots T n:ℝ)/n)
    push_cast
    rw [mul_div_mul_comm]

private lemma count_roots (T : Finset ℕ) (d : ℕ) [NeZero d] :
    Nat.count (fun n => d ∣ code T n) d=roots T d := by
  rw [Nat.count_eq_card_filter_range,roots_eq_filter]
  apply Finset.card_bij' (fun (n : ℕ) _ => (n:ZMod d)) (fun (z : ZMod d) _ => z.val)
  · intro n hn
    exact mem_filter.2 ⟨mem_univ _,(code_divides T n d).1 (mem_filter.1 hn).2⟩
  · intro z hz
    exact mem_filter.2 ⟨mem_range.2 (ZMod.val_lt z),(code_divides T z.val d).2
      (by simpa only [ZMod.natCast_zmod_val] using (mem_filter.1 hz).2)⟩
  · intro n hn
    simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt (mem_range.1 (mem_filter.1 hn).1)
  · intro z _
    simp

/-- All complete periods have the exact root count. The remaining incomplete
period costs at most one modulus in absolute error. -/
theorem interval_error (T : Finset ℕ) (N d : ℕ) [NeZero d] :
    |(((range N).filter fun n => d ∣ code T n).card:ℝ)-rho T d*N| ≤ d := by
  let F (n : ℕ) := d ∣ code T n
  have periodic (a k : ℕ) : F (a+k*d) ↔ F a := by
    change d∣code T (a+k*d) ↔ d∣code T a
    simp [code_divides]
  have blocks (k : ℕ) : Nat.count F (k*d)=k*roots T d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hf : Nat.count (fun i => F (i+d)) (k*d)=Nat.count F (k*d) := by
        simp only [Nat.count_eq_card_filter_range]
        congr 1
        exact filter_congr (fun i _ => by simpa using periodic i 1)
      rw [Nat.succ_mul,Nat.count_add' _ _ _,hf,ih,show Nat.count F d=roots T d from count_roots ..,Nat.succ_mul]
  let k := N/d
  let c := roots T d
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hlow : k*d≤N := Nat.div_mul_le_self N d
  have hhigh : N<(k+1)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [k];omega)
  have hlo := Nat.count_monotone F hlow
  have hup := Nat.count_monotone F hhigh.le
  rw [blocks] at hlo hup
  change k*c≤Nat.count F N at hlo
  change Nat.count F N≤(k+1)*c at hup
  have hc : c≤d := by rw [show c=Nat.count F d from (count_roots ..).symm]; exact Nat.count_le _
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hlow' : (k:ℝ)*d≤N := by exact_mod_cast hlow
  have hhigh' : (N:ℝ)≤(k+1:ℝ)*d := by exact_mod_cast hhigh.le
  have hlo' : (k:ℝ)*c≤(Nat.count F N:ℝ) := by exact_mod_cast hlo
  have hup' : (Nat.count F N:ℝ)≤(k+1:ℝ)*c := by exact_mod_cast hup
  have hc' : (c:ℝ)≤d := by exact_mod_cast hc
  have hr : 0≤(c:ℝ)/d := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlow' hr
  have h2 := mul_le_mul_of_nonneg_left hhigh' hr
  have e (t : ℝ) : (c:ℝ)/d*(t*d)=t*c := by field_simp
  rw [e] at h1 h2
  rw [← Nat.count_eq_card_filter_range]
  change |(Nat.count F N:ℝ)-(c:ℝ)/d*N|≤d
  exact abs_le.2 ⟨by linarith,by linarith⟩

end A399669.TupleSieve
#print axioms A399669.TupleSieve.roots_mul
#print axioms A399669.TupleSieve.roots_prime
#print axioms A399669.TupleSieve.interval_error
