import Mathlib

namespace SomuTran.Density

/-- Roots of the integral quadratic used in each local parameterization. -/
abbrev Roots (a b n m : ℕ) :=
  {x : ZMod m // (a : ZMod m)*x^2-b*x=n}

/-- The CRT splits the entire solution set, including multiplicities. -/
lemma roots_mul (a b n : ℕ) {m p : ℕ} (hc : m.Coprime p) :
    Nat.card (Roots a b n (m*p)) = Nat.card (Roots a b n m)*Nat.card (Roots a b n p) := by
  let E := ZMod.chineseRemainder hc
  have he (x : ZMod (m*p)) :
      (a : ZMod (m*p))*x^2-b*x=n ↔
      ((a : ZMod m)*(E x).1^2-b*(E x).1=n ∧ (a : ZMod p)*(E x).2^2-b*(E x).2=n) := by
    rw [← E.injective.eq_iff]
    simp [Prod.ext_iff, sq]
  let e : Roots a b n (m*p) ≃ (Roots a b n m × Roots a b n p) :=
    { toFun := fun ⟨x,h⟩ => (⟨(E x).1,((he x).1 h).1⟩, ⟨(E x).2,((he x).1 h).2⟩)
      invFun := fun (x,y) => ⟨E.symm (x.1,y.1),(he _).2 (by simp [x.2,y.2])⟩
      left_inv := fun ⟨x,h⟩ => Subtype.ext (by simp)
      right_inv := fun (x,y) => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  exact (Nat.card_congr e).trans (Nat.card_prod ..)

/-- A nonzero square discriminant at an odd prime supplies two distinct solutions. -/
lemma two_roots {p a b n f : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : (a : ZMod p) ≠ 0) (hf : (f : ZMod p) ≠ 0)
    (hdisc : ∃ r : ZMod p, r ≠ 0 ∧ r^2=((f : ZMod p)*b)^2+4*(f:ZMod p)^2*a*n) :
    2 ≤ Nat.card (Roots a b n p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  obtain ⟨r,hr,h⟩ := hdisc
  let t := r/(f:ZMod p)
  have ht : t ≠ 0 := div_ne_zero hr hf
  have hsq : t^2=(b:ZMod p)^2+4*a*n := by
    dsimp [t]
    field_simp [hf]
    linear_combination h
  have root (u : ZMod p) (hu : u^2=t^2) :
      (a : ZMod p)*(((b:ZMod p)+u)/(2*a))^2-b*(((b:ZMod p)+u)/(2*a))=n := by
    field_simp [ha,h2]
    first | linear_combination (a:ZMod p) * (hu.trans hsq) | linear_combination (hu.trans hsq)
  let x : Roots a b n p := ⟨((b:ZMod p)+t)/(2*a),root t rfl⟩
  let y : Roots a b n p := ⟨((b:ZMod p)+(-t))/(2*a),root (-t) (by ring)⟩
  have hxy : x ≠ y := by
    intro hxy
    have hh := congrArg Subtype.val hxy
    change ((b:ZMod p)+t)/(2*a)=((b:ZMod p)+(-t))/(2*a) at hh
    have hd := (div_left_inj' (mul_ne_zero h2 ha)).1 hh
    have hz : (2:ZMod p)*t=0 := by linear_combination hd
    exact (mul_ne_zero h2 ht) hz
  let : Nontrivial (Roots a b n p) := ⟨x,y,hxy⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- If every difference quotient is a unit at a prime, the polynomial permutes all
powers of that prime. A unique root suffices at the distinguished growing modulus. -/
lemma one_root_pow (a b n d j : ℕ) (hd : d ≠ 0)
    (unit : ∀ z : ℤ, IsCoprime (d:ℤ) ((a:ℤ)*z-b)) :
    1 ≤ Nat.card (Roots a b n (d^j)) := by
  let : NeZero (d^j) := ⟨pow_ne_zero _ hd⟩
  let F := fun x : ZMod (d^j) => (a : ZMod (d^j))*x^2-b*x
  have hi : F.Injective := by
    intro x y h
    let z : ℤ := x.val+y.val
    have hu := (ZMod.coe_int_isUnit_iff_isCoprime ((a:ℤ)*z-b) (d^j)).2 (by
      push_cast
      exact (unit z).pow_left)
    have hu' : IsUnit ((a : ZMod (d^j))*(x+y)-b) := by simpa [z] using hu
    have hz : (x-y)*((a:ZMod (d^j))*(x+y)-b)=0 := by
      dsimp [F] at h
      linear_combination h
    obtain ⟨v,hv⟩ := hu'
    rw [←hv] at hz
    exact sub_eq_zero.mp (by simpa using congrArg (· * (↑v⁻¹ : ZMod (d^j))) hz)
  obtain ⟨x,h⟩ := Finite.surjective_of_injective hi (n:ZMod (d^j))
  let : Nonempty (Roots a b n (d^j)) := ⟨⟨x,h⟩⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos

/-- All prime factors in the product are new both to the base and to each other. -/
lemma roots_product (a b n base : ℕ) (Q : Finset ℕ) (hb : 1 ≤ Nat.card (Roots a b n base))
    (hloc : ∀ p ∈ Q, p.Prime ∧ base.Coprime p ∧ 2 ≤ Nat.card (Roots a b n p)) :
    2^Q.card ≤ Nat.card (Roots a b n (base*∏ p ∈ Q, p)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using hb
  | @insert p Q hp ih =>
    obtain ⟨pp,hc,ht⟩ := hloc p (by simp)
    have hrest (i) (hi : i∈Q) := hloc i (Finset.mem_insert_of_mem hi)
    have hcop : (∏ i ∈ Q, i).Coprime p :=
      Nat.Coprime.prod_left fun i hi => (hrest i hi).1.coprime_iff_not_dvd.2 (by
        intro h
        have h' := (Nat.prime_dvd_prime_iff_eq (hrest i hi).1 pp).1 h
        exact hp (h' ▸ hi))
    rw [Finset.card_insert_of_notMem hp,Finset.prod_insert hp,←mul_assoc,
      mul_right_comm base p,roots_mul _ _ _ (hc.mul_left hcop)]
    exact (pow_succ 2 Q.card) ▸ Nat.mul_le_mul (ih hrest) ht

/-- Somu and Tran's ordinary polygonal number, evaluated at nonnegative indices. -/
def ordinary (s k : ℕ) := k*((s-2)*k-(s-4))/2

/-- The discriminant condition of the paper, with both nonzero conditions explicit. -/
def Good (s n p : ℕ) :=
  p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2 ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2=((s-4:ℕ):ZMod p)^2+8*((s-2:ℕ):ZMod p)*n

lemma local_of_good {s n p a b f : ℕ} (hg : Good s n p) (hf : f=1 ∨ f=2)
    (hb : f*b=s-4) (ha : f^2*a=2*(s-2)) : 2 ≤ Nat.card (Roots a b n p) := by
  obtain ⟨pp,h5,hA,r,hr,h⟩ := hg
  let : Fact p.Prime := ⟨pp⟩
  have hp2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide : 0<2) h)
  have hpA : ((s-2:ℕ):ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.2 hA
  have h a' b' (h' : a'=b') := congrArg (fun v : ℕ => (v:ZMod p)) h'
  have ha' := h _ _ ha
  have hb' := h _ _ hb
  push_cast at ha' hb'
  refine two_roots (f:=f) pp h5 (fun h0 => (mul_ne_zero hp2 hpA) (by simpa [h0] using ha'.symm))
    (by rcases hf with rfl|rfl; exact_mod_cast (one_ne_zero : (1:ZMod p) ≠ 0); exact_mod_cast hp2) ⟨r,hr,?_⟩
  calc
    _ = ((s-4:ℕ):ZMod p)^2+8*((s-2:ℕ):ZMod p)*n := ‹r^2 = _›
    _ = _ := by rw [← hb']; linear_combination -4*(n:ZMod p)*ha'

/-- Passing from modular roots to distinct nonnegative indices retains every solution. -/
lemma ordinary_indices {s n m d a b : ℕ} (hm : 0 < m) (hd : 0 < d) (hd2 : d ≤ 2)
    (hpoly : ∀ u : ℕ, (ordinary s (d*u) : ℤ)=(a:ℤ)*u^2-b*u) :
    Nat.card (Roots a b n m) ≤
      ((Finset.range (2*m)).filter (fun k => ordinary s k ≡ n [MOD m])).card := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let F (x : Roots a b n m) := d*x.val.val
  have hi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply ZMod.val_injective
    exact Nat.eq_of_mul_eq_mul_left hd h
  let T := (Finset.range (2*m)).filter (fun k => ordinary s k ≡ n [MOD m])
  have hF (x : Roots a b n m) : F x∈T := by
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_range.2 ((Nat.mul_lt_mul_of_pos_left x.val.val_lt hd).trans_le (by gcongr)), ?_⟩
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have h := congrArg (fun z : ℤ => (z:ZMod m)) (hpoly x.val.val)
    push_cast at h
    simpa [F,x.property] using h
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact (Finset.card_image_of_injective _ hi).symm.le.trans
    (Finset.card_le_card (Finset.image_subset_iff.2 fun x _ => hF x))

private lemma ordinary_double {s : ℕ} (u : ℕ) :
    (ordinary s (2*u):ℤ)=2*((s-2:ℕ):ℤ)*u^2-((s-4:ℕ):ℤ)*u := by
  cases u with
  | zero => simp [ordinary]
  | succ u =>
    have hb : s-4 ≤ (s-2)*(2*(u+1)) :=
      (by omega : s-4 ≤ s-2).trans (Nat.le_mul_of_pos_right _ (by positivity))
    unfold ordinary
    rw [mul_assoc 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast [Nat.cast_sub hb]
    ring

lemma ordinary_even {s a b : ℕ} (hA : s-2=2*a) (hB : s-4=2*b) (hb : b ≤ a) (u : ℕ) :
    (ordinary s u:ℤ)=(a:ℤ)*u^2-b*u := by
  cases u with
  | zero => simp [ordinary]
  | succ u =>
    have hle : b ≤ a*(u+1) := hb.trans (Nat.le_mul_of_pos_right _ (by positivity))
    unfold ordinary
    rw [hA,hB,mul_assoc 2 a,←Nat.mul_sub,←mul_assoc,mul_comm (u+1) 2,mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast [Nat.cast_sub hle]
    ring

private lemma base_coprime {s n p : ℕ} (h : Good s n p) :
    (2:ℕ).Coprime p ∧ (3:ℕ).Coprime p := by
  obtain ⟨hp,h5,_⟩ := h
  constructor <;> apply Nat.Coprime.symm <;> apply hp.coprime_iff_not_dvd.2 <;> intro h
  · have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  · have := Nat.le_of_dvd (by decide : 0<3) h
    omega

/-- The modulus used to produce practical remainders. -/
def base (s j : ℕ) := if s%12=8 then 2*3^j else 2^j

/-- Each good prime doubles the number of distinct ordinary indices below twice the modulus.
The prime-power exponent is arbitrary, and the finite set can be any subset of good primes. -/
theorem ordinary_root_multiplicity {s n : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (j : ℕ) (Q : Finset ℕ) (hq : ∀ p ∈ Q, Good s n p) :
    let M := base s j * ∏ p ∈ Q, p
    2^Q.card ≤ ((Finset.range (2*M)).filter (fun k => ordinary s k ≡ n [MOD M])).card := by
  have hb0 : 0 < base s j := by unfold base; split <;> positivity
  have HM := Nat.mul_pos hb0 (Finset.prod_pos fun p hp => (hq p hp).1.pos)
  have finish (a b d f : ℕ) (hd : 0 < d) (hd2 : d ≤ 2) (hf : f=1 ∨ f=2)
      (hB : f*b=s-4) (hA : f^2*a=2*(s-2))
      (hpoly : ∀ u : ℕ, (ordinary s (d*u):ℤ)=(a:ℤ)*u^2-b*u)
      (hbase : 1 ≤ Nat.card (Roots a b n (base s j))) :
      2^Q.card ≤ ((Finset.range (2*(base s j * ∏ p ∈ Q,p))).filter
        (fun k => ordinary s k ≡ n [MOD (base s j * ∏ p ∈ Q,p)])).card := by
    apply (roots_product a b n _ Q hbase _).trans (ordinary_indices HM hd hd2 hpoly)
    intro p hp
    obtain ⟨hc2,hc3⟩ := base_coprime (hq p hp)
    have hc : (base s j).Coprime p := by
      unfold base
      split
      · exact hc2.mul_left (hc3.pow_left j)
      · exact hc2.pow_left j
    exact ⟨(hq p hp).1,hc,local_of_good (hq p hp) hf hB hA⟩
  by_cases h8 : s%12=8
  · obtain ⟨t,rfl⟩ : ∃ t, s=12*t+8 := ⟨s/12,by omega⟩
    apply finish (6*t+3) (6*t+2) 1 2 (by decide) (by decide) (Or.inr rfl) (by omega)
      (by norm_num; omega)
    · intro u
      simpa using ordinary_even (s:=12*t+8) (a:=6*t+3) (b:=6*t+2) (by omega) (by omega) (by omega) u
    rw [base,if_pos h8,roots_mul _ _ _ ((by decide : Nat.Coprime 2 3).pow_right j)]
    have htwo : 1 ≤ Nat.card (Roots (6*t+3) (6*t+2) n 2) := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_pos_iff.2
      refine ⟨⟨(n:ZMod 2),?_⟩⟩
      have hsq : ∀ x : ZMod 2, x^2=x := by decide
      push_cast
      have h6 : (6:ZMod 2)=0 := by decide
      have h3 : (3:ZMod 2)=1 := by decide
      have h2 : (2:ZMod 2)=0 := by decide
      simp [h6,h3,h2,hsq]
    apply Nat.mul_pos htwo
    apply one_root_pow _ _ _ _ _ (by decide)
    intro z
    refine ⟨1-(2*(t:ℤ)+1)*z+2*t,1,?_⟩
    push_cast
    ring
  · by_cases ho : s%2=1
    · obtain ⟨t,rfl⟩ : ∃ t, s=2*t+5 := ⟨(s-5)/2,by omega⟩
      apply finish (4*t+6) (2*t+1) 2 1 (by decide) (by decide) (Or.inl rfl) (by omega)
        (by norm_num; omega)
      · intro u
        rw [ordinary_double,show 2*t+5-2=2*t+3 by omega, show 2*t+5-4=2*t+1 by omega]
        push_cast
        ring
      rw [base,if_neg h8]
      apply one_root_pow _ _ _ _ _ (by decide)
      intro z
      refine ⟨(2*(t:ℤ)+3)*z-t,-1,?_⟩
      push_cast
      ring
    · obtain ⟨t,rfl⟩ : ∃ t, s=4*t+6 := ⟨(s-6)/4,by omega⟩
      apply finish (2*t+2) (2*t+1) 1 2 (by decide) (by decide) (Or.inr rfl) (by omega)
        (by norm_num; omega)
      · intro u
        simpa using ordinary_even (s:=4*t+6) (a:=2*t+2) (b:=2*t+1) (by omega) (by omega) (by omega) u
      rw [base,if_neg h8]
      apply one_root_pow _ _ _ _ _ (by decide)
      intro z
      refine ⟨((t:ℤ)+1)*z-t,-1,?_⟩
      push_cast
      ring

end SomuTran.Density

#print axioms SomuTran.Density.ordinary_root_multiplicity
