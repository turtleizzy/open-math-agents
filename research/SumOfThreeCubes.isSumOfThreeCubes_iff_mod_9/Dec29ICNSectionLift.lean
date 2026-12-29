import Dec29ICNSectionCount

/-! Lift the excluded Fermat classes to classes that hit the boundary
modulo p but miss its thickening modulo p squared. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Finset
open scoped Classical

variable {p : ℕ}

def drop (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) _

def down (v : Triple (ZMod (p^2))) : Triple (ZMod p) :=
  (drop p v.1,drop p v.2.1,drop p v.2.2)

def level {K : Type*} [CommRing K] (v : Triple K) := v.1^3+v.2.1^3+v.2.2^3

def raised (p : ℕ) [NeZero p] :=
  (univ : Finset (Triple (ZMod (p^2)))).filter fun v => down v ∈ ruled p

def ban (p : ℕ) [NeZero p] := (raised p).filter fun v => level v≠0

variable [hp : Fact p.Prime]

theorem drop_zero (x : ZMod (p^2)) : (p:ZMod (p^2))*x=0 ↔ drop p x=0 := by
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [←Nat.cast_mul,ZMod.natCast_eq_zero_iff,map_natCast,ZMod.natCast_eq_zero_iff,sq]
  exact Nat.mul_dvd_mul_iff_left hp.out.pos

private def digit (x i : ZMod p) : ZMod (p^2) := x.val+(p:ZMod (p^2))*i.val

private theorem digit_out (x i : ZMod p) : drop p (digit x i)=x := by
  simp [digit]

private theorem digit_inj {x i y j : ZMod p} (e : digit x i=digit y j) :
    x=y ∧ i=j := by
  have eq := congrArg (drop p) e
  rw [digit_out,digit_out] at eq
  subst y
  unfold digit at e
  have d := sub_eq_zero.mpr (add_left_cancel e)
  rw [←mul_sub,drop_zero] at d
  exact ⟨rfl,by simpa [sub_eq_zero] using d⟩

private def digits (w : Triple (ZMod p) × Triple (ZMod p)) : Triple (ZMod (p^2)) :=
  (digit w.1.1 w.2.1,digit w.1.2.1 w.2.2.1,digit w.1.2.2 w.2.2.2)

private theorem digits_inj : Function.Injective (digits (p:=p)) := by
  rintro ⟨⟨a,b,c⟩,⟨x,y,z⟩⟩ ⟨⟨d,e,f⟩,⟨r,s,t⟩⟩ h
  simp only [digits,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := digit_inj h.1
  obtain ⟨rfl,rfl⟩ := digit_inj h.2.1
  obtain ⟨rfl,rfl⟩ := digit_inj h.2.2
  rfl

theorem raised_lower : (ruled p).card*p^3 ≤ (raised p).card := by
  let T := ruled p ×ˢ (univ : Finset (Triple (ZMod p)))
  have h : T.card=(ruled p).card*p^3 := by
    simp [T,Triple,ZMod.card,pow_succ,mul_assoc]
  rw [←h]
  apply card_le_card_of_injOn digits _ digits_inj.injOn
  rintro ⟨⟨a,b,c⟩,⟨x,y,z⟩⟩ hv
  simp only [mem_coe,T,mem_product] at hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [down,digits,digit_out] using hv.1

private def bump (v : Triple (ZMod (p^2))) : Triple (ZMod (p^2)) :=
  (v.1+p,v.2)

omit hp in
private theorem bump_inj : Function.Injective (bump (p:=p)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [bump] using h

theorem ban_lower (large : 100≤p) : (raised p).card ≤ 2*(ban p).card := by
  have three : (3:ZMod p)≠0 := by
    rw [show (3:ZMod p)=((3:ℕ):ZMod p) by norm_num,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have sq0 : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have le : ((raised p).filter (fun v => level v=0)).card ≤ (ban p).card := by
    apply card_le_card_of_injOn bump _ bump_inj.injOn
    rintro ⟨x,y,z⟩ hv
    simp only [ban,raised,mem_coe,mem_filter,mem_univ,true_and] at hv ⊢
    obtain ⟨ru,zero⟩ := hv
    refine ⟨by simpa [down,bump] using ru,?_⟩
    have xn : drop p x≠0 := (mem_filter.mp (mem_filter.mp ru).1).2.1
    intro zero'
    change x^3+y^3+z^3=0 at zero
    change (x+(p:ZMod (p^2)))^3+y^3+z^3=0 at zero'
    have d : (p:ZMod (p^2))*(3*x^2)=0 := by
      linear_combination zero'-zero-(3*x+p)*sq0
    rw [drop_zero,map_mul,map_ofNat,map_pow] at d
    exact mul_ne_zero three (pow_ne_zero 2 xn) d
  have add := card_filter_add_card_filter_not (s:=raised p) (fun v => level v=0)
  change ((raised p).filter (fun v => level v=0)).card + (ban p).card=(raised p).card at add
  omega

theorem ban_count (ap : p%9=4) (large : 100≤p) : p^5 ≤ 144*(ban p).card := by
  calc
    _ = p^2*p^3 := by ring
    _ ≤ 72*(ruled p).card*p^3 := Nat.mul_le_mul_right _ (ruled_count ap large)
    _ = 72*((ruled p).card*p^3) := by ring
    _ ≤ 72*(2*(ban p).card) := Nat.mul_le_mul_left _ (raised_lower.trans (ban_lower large))
    _ = _ := by ring

#print axioms raised_lower
#print axioms ban_lower
#print axioms ban_count
end ThreeCubesResearch.ICN.Section
