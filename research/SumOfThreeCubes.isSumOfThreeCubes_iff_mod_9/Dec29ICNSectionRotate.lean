import Dec29ICNSectionLocal

/-! A fixed order-three symmetry excludes at least half the ordinary reduction
classes for every choice of the pair of norms. -/
namespace ThreeCubesResearch.ICN.Section
open Finset

abbrev Triple (K : Type*) := K × K × K

def ordinary {K : Type*} [CommRing K] (v : Triple K) : Prop :=
  v.1≠0 ∧ v.2.1≠0 ∧ v.2.2≠0 ∧ v.1^3+v.2.1^3+v.2.2^3=0

def okay {K : Type*} [CommRing K] (v : Triple K) : Prop :=
  Match (v.1+v.2.1) (v.2.1+v.2.2)

variable {K : Type*} [Field K]

theorem ordinary.units {x y z : K} (h : ordinary (x,y,z)) :
    x+y≠0 ∧ y+z≠0 := by
  rcases h with ⟨hx,_,hz,e⟩
  change x^3+y^3+z^3=0 at e
  constructor
  · intro f
    apply pow_ne_zero 3 hz
    linear_combination e - (x^2-x*y+y^2)*f
  intro f
  apply pow_ne_zero 3 hx
  linear_combination e - (y^2-y*z+z^2)*f

def twist (r : K) (v : Triple K) : Triple K := (r*v.1,v.2.1,r^2*v.2.2)

theorem twist_inj {r : K} (hr : r^3=1) : Function.Injective (twist r) := by
  have rn : r≠0 := fun q => by simp [q] at hr
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simp [twist,rn] at h
  simp [h]

theorem ordinary.twisted {v : Triple K} (h : ordinary v) {r : K} (hr : r^3=1) :
    ordinary (Section.twist r v) := by
  obtain ⟨hx,hy,hz,e⟩ := h
  have rn : r≠0 := fun q => by simp [q] at hr
  have rr : (r^2)^3=1 := by rw [pow_right_comm,hr,one_pow]
  exact ⟨mul_ne_zero rn hx,hy,mul_ne_zero (pow_ne_zero 2 rn) hz,by
    simpa [Section.twist,mul_pow,hr,rr] using e⟩

theorem ordinary.exclude {v : Triple K} (h : ordinary v) (ok : okay v)
    {r : K} (hr : r^3=1) (hn : ∀ w : K, w^3≠r) (three : (3:K)≠0) :
    ¬okay (twist r v) := by
  rcases v with ⟨x,y,z⟩
  intro ok'
  have rn : r≠0 := fun q => by simp [q] at hr
  have h' := h.twisted hr
  have ⟨_,yz⟩ := h.units
  have ⟨rx,rz⟩ := h'.units
  obtain ⟨b,hb⟩ := ok
  obtain ⟨c,hc⟩ := ok'
  change x+y=(y+z)*b^3 at hb
  change r*x+y=(y+r^2*z)*c^3 at hc
  change r*x+y≠0 at rx
  change y+r^2*z≠0 at rz
  have cn : c≠0 := by intro u;apply rx;rw [hc,u];ring
  have rr : (r^2)^3=1 := by rw [pow_right_comm,hr,one_pow]
  have e : x^3+y^3+z^3=0 := h.2.2.2
  have e₁ : (r*x)^3+y^3+z^3=0 := by rw [mul_pow,hr,one_mul,e]
  have e₂ : x^3+y^3+(r^2*z)^3=0 := by rw [mul_pow,rr,one_mul,e]
  have xz : x+r^2*z≠0 := by
    intro hx
    have hy : y≠0 := h.2.1
    apply pow_ne_zero 3 hy
    linear_combination e₂-(x^2-x*(r^2*z)+(r^2*z)^2)*hx
  have eqx : r*x+z=r*(x+r^2*z) := by linear_combination -z*hr
  have e₃ : (r*x+y+z)^3=3*(r*x+y)*(y+z)*(r*x+z) := by linear_combination e₁
  have e₄ : (x+y+r^2*z)^3=3*(x+y)*(y+r^2*z)*(x+r^2*z) := by linear_combination e₂
  have mn : x+y+r^2*z≠0 := by
    intro q
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero three h.units.1) rz) xz
    rw [←e₄,q,zero_pow (by decide)]
  apply hn ((r*x+y+z)*b/((x+y+r^2*z)*c))
  rw [div_pow,div_eq_iff (pow_ne_zero 3 (mul_ne_zero mn cn)),mul_pow,mul_pow,e₃,e₄,hb,hc,eqx]
  ring

variable {p : ℕ} [hp : Fact p.Prime]

theorem noncube_root (ap : p%9=4) :
    ∃ r : ZMod p, r^3=1 ∧ ∀ w : ZMod p, w^3≠r := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have dv : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 dv
  have e : u^3=1 := hu ▸ pow_orderOf_eq_one u
  have hr := congrArg Units.val e
  change (u:ZMod p)^3=1 at hr
  refine ⟨u,hr,?_⟩
  intro w hw
  have wn : w≠0 := by intro z; exact u.ne_zero (by rw [←hw,z,zero_pow (by decide)])
  have he := ZMod.pow_card_sub_one_eq_one wn
  rw [show p-1=3*(3*(p/9)+1) by omega,pow_mul,hw,pow_succ,pow_mul,hr,one_pow,one_mul] at he
  have ux : u=1 := Units.ext he
  rw [ux,orderOf_one] at hu
  contradiction

open scoped Classical in
noncomputable def ordset (p : ℕ) [NeZero p] := (univ : Finset (Triple (ZMod p))).filter ordinary

open scoped Classical in
noncomputable def ruled (p : ℕ) [NeZero p] := (ordset p).filter (fun v => ¬okay v)

theorem ruled_lower (ap : p%9=4) :
    (ordset p).card ≤ 2*(ruled p).card := by
  classical
  obtain ⟨r,hr,hn⟩ := noncube_root ap
  have three : (3:ZMod p)≠0 := by
    rw [show (3:ZMod p)=((3:ℕ):ZMod p) by norm_num,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have le : ((ordset p).filter okay).card ≤ (ruled p).card := by
    apply card_le_card_of_injOn (twist r) _ (twist_inj hr).injOn
    intro v hv
    simp only [ruled,ordset,Finset.mem_coe,mem_filter,mem_univ,true_and] at hv ⊢
    exact ⟨hv.1.twisted hr,hv.1.exclude hv.2 hr hn three⟩
  have add := card_filter_add_card_filter_not (s:=ordset p) okay
  unfold ruled at *
  omega

#print axioms ordinary.exclude
#print axioms noncube_root
#print axioms ruled_lower
end ThreeCubesResearch.ICN.Section
