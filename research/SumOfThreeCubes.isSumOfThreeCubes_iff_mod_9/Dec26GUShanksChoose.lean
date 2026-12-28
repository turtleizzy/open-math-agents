import Dec26GUShanksRows

/-! Choose a single multiplier meeting the local requirements at two and three. -/
namespace ThreeCubesResearch.GUShanks

section
variable {K : Type*} [CommRing K]

def g0 (n d x : K) := x^3+n^2*d^3
def R0 (n d x i : K) := (g0 n d x ^ 3+n)*i
def test (n d x i : K) : K :=
  4*(n-(g0 n d x-d*R0 n d x i)^3)-g0 n d x ^ 3-27*g0 n d x

end

private def target (k : Fin 9) : ZMod 81 := 6+9*(k.val:ZMod 81)

private theorem find₁ : ∀ k : Fin 9,
    ∃ d : ZMod 81, 27*d=54 ∧ test (target k) d 1 1=0 := by
  intro k
  fin_cases k
  · exact ⟨17,by decide⟩
  · exact ⟨14,by decide⟩
  · exact ⟨20,by decide⟩
  · exact ⟨8,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨26,by decide⟩
  · exact ⟨23,by decide⟩
  · exact ⟨2,by decide⟩

private theorem find₇ : ∀ k : Fin 9,
    ∃ d : ZMod 81, 27*d=54 ∧ test (target k) d 7 4=0 := by
  intro k
  fin_cases k
  · exact ⟨20,by decide⟩
  · exact ⟨26,by decide⟩
  · exact ⟨14,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨8,by decide⟩
  · exact ⟨23,by decide⟩

def Choice (n d w : ℤ) : Prop :=
  0<d ∧ (n%2=0 ∧ d%2=0 ∧ w=1 ∨ n%2=1 ∧ d%8=3*n%8 ∧ w=4) ∧
  (n%9=6 ∧ d%3=2 ∧
      (w=1 ∧ 81∣test n d 1 1 ∨ w=4 ∧ 81∣test n d 7 4) ∨
    n%9=0 ∧ d%3=2 ∨ n%9=1 ∧ d%3=1 ∨ n%9=2 ∧ d%3=0)

variable {n d w : ℤ}

theorem Choice.use (h : Choice n d w) : Use n (n*d^3) w := by
  rcases h.2.1 with ⟨_,_,e⟩|⟨hn,hd,e⟩
  · exact Or.inl e
  refine Or.inr ⟨e,?_⟩
  have eq : (d:ZMod 8)=3*n := by
    have e : (d:ZMod 8)=(↑(3*n:ℤ):ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff ..).mpr hd
    simpa using e
  have odd : (4:ZMod 8)*n=4 := by
    have hv : (↑(4*n:ℤ):ZMod 8)=(↑(4:ℤ):ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff ..).mpr
        (show 4*n ≡ 4 [ZMOD (↑(8:ℕ):ℤ)] by unfold Int.ModEq; norm_num; omega)
    simpa using hv
  push_cast
  rw [eq]
  exact (show ∀ y : ZMod 8, 4*y=4 → y^2=1 ∧ y*(3*y)^3=3 by decide) _ odd

private theorem lift (t : ZMod 81) (r : ℤ) :
    ∃ d : ℤ, 0<d ∧ (d:ZMod 81)=t ∧ d%8=r%8 := by
  let d : ℤ := t.val+81*((r-t.val)%8+8)
  refine ⟨d,by unfold d; omega,?_,by unfold d; omega⟩
  unfold d
  push_cast
  rw [show (81:ZMod 81)=0 by decide,zero_mul,add_zero,ZMod.natCast_zmod_val]

private theorem difficult (hn : n%9=6) (x i : ℤ)
    (o : ∀ k : Fin 9, ∃ v : ZMod 81, 27*v=54 ∧ test (target k) v x i=0) :
    ∃ d : ℤ, 0<d ∧ d%8=(if n%2=0 then 0 else 3*n%8) ∧ d%3=2 ∧ 81∣test n d x i := by
  let k : Fin 9 := ⟨(n/9%9).toNat,by omega⟩
  have hval : (↑k.val:ℤ)=n/9%9 := by simp [k,Int.toNat_of_nonneg (show 0≤n/9%9 by omega)]
  have hn' : target k=(n:ZMod 81) := by
    have e : (↑(6+9*(↑k.val:ℤ):ℤ):ZMod 81)=(n:ZMod 81) :=
      (ZMod.intCast_eq_intCast_iff ..).mpr
        (show 6+9*(↑k.val:ℤ) ≡ n [ZMOD (↑(81:ℕ):ℤ)] by unfold Int.ModEq; norm_num; omega)
    simpa [target] using e
  obtain ⟨v,hv,ht⟩ := o k
  rw [hn'] at ht
  obtain ⟨d,p,eq,hd⟩ := lift v (if n%2=0 then 0 else 3*n)
  refine ⟨d,p,by split_ifs at hd ⊢ <;> omega,?_,?_⟩
  · have h : (↑(27*d:ℤ):ZMod 81)=(↑(54:ℤ):ZMod 81) := by
      push_cast
      rw [eq,hv]
    have h' := (ZMod.intCast_eq_intCast_iff ..).mp h
    unfold Int.ModEq at h'
    norm_num at h'
    omega
  change (↑(81:ℕ):ℤ) ∣ test n d x i
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold test R0 g0 at ht ⊢
  push_cast
  rw [eq]
  exact ht

theorem choose_single (hn : n%9=6) : ∃ d : ℤ, d%3=2 ∧ 81∣test n d 1 1 := by
  obtain ⟨d,_,_,p,h⟩ := difficult hn 1 1 (by simpa using find₁)
  exact ⟨d,p,h⟩

theorem choose (hn : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=6) : ∃ d w : ℤ, Choice n d w := by
  by_cases h : n%9=6
  · by_cases e : n%2=0
    · obtain ⟨d,p,hd,u,v⟩ := difficult h 1 1 (by simpa using find₁)
      rw [if_pos e] at hd
      exact ⟨d,1,p,.inl ⟨e,by omega,rfl⟩,.inl ⟨h,u,.inl ⟨rfl,v⟩⟩⟩
    obtain ⟨d,p,hd,u,v⟩ := difficult h 7 4 (by simpa using find₇)
    rw [if_neg e] at hd
    exact ⟨d,4,p,.inr ⟨by omega,hd,rfl⟩,.inl ⟨h,u,.inr ⟨rfl,v⟩⟩⟩
  let r := (2-n)%3
  let a := if n%2=0 then 0 else 3*n
  let d := r+3*((3*(a-r))%8+8)
  have dp : 0<d := by unfold d r; omega
  have dr : d%3=(2-n)%3 := by unfold d r; omega
  have da : d%8=a%8 := by unfold d; omega
  refine ⟨d,if n%2=0 then 1 else 4,dp,?_,.inr ?_⟩
  · unfold a at da
    split_ifs at da ⊢ <;> omega
  omega

#print axioms choose
#print axioms Choice.use
end ThreeCubesResearch.GUShanks
