import Dec27IDBasisOutput
import Dec27IDBasisDen

/-! Exact image and smallest regular table producing an assigned pair. -/

namespace ThreeCubesResearch.ID.Basis

variable {A B : ℚ} {s k m : ℤ}

theorem lift {b c P Q : ℤ} (hb : b≠0) (hc : c≠0)
    (h1 : c*A=(b:ℚ)*P) (h2 : b*B=(c:ℚ)*Q)
    (hd : b ∣ P*Q) (he : c ∣ P*Q) (hk : A*B*(2*s-A-B)=k) :
    ∃ t : Table, t.Regular ∧ t.Good s k ∧ t.Chart A B ∧ t.b=b ∧ t.c=c := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := he
  let t : Table := ⟨2*s-2*c-b+P-u,b,c,2*s-2*b-c+Q-v,P-c,Q-b⟩
  have hr : t.Regular := ⟨hb,hc⟩
  have hp : t.P=P := by dsimp [t,Table.P];ring
  have hq : t.Q=Q := by dsimp [t,Table.Q];ring
  have ht : t.Chart A B := by
    rw [Table.Chart,hp,hq]
    exact ⟨h1,h2⟩
  have hx : t.X s=0 := by
    rw [Table.X,hp]
    dsimp only [t]
    linear_combination -hu
  have hy : t.Y s=0 := by
    rw [Table.Y,hq]
    dsimp only [t]
    linear_combination -hv
  have hg := t.chart_level hr ht (show t.Good s (t.G s) from ⟨hx,hy,rfl⟩)
  have hgh : t.G s=k := by exact_mod_cast hg.symm.trans hk
  exact ⟨t,hr,⟨hx,hy,hgh⟩,ht,rfl,rfl⟩

theorem minimal (he : A*B=m) (hk : A*B*(2*s-A-B)=k) :
    ∃ t : Table, t.Regular ∧ t.Good s k ∧ t.Chart A B ∧
      t.b=B.den ∧ t.c=A.den ∧ (t.b*t.c).natAbs=A.den.lcm B.den := by
  have he' : B*A=m := by rw [mul_comm];exact he
  have hk' : B*A*(2*s-B-A)=k := by linear_combination hk
  obtain ⟨P,hp⟩ := numerator he
  obtain ⟨Q,hq⟩ := numerator he'
  have h1 : (A.den:ℚ)*A=(B.den:ℚ)*P := by rw [Rat.den_mul_eq_num,hp];push_cast;rfl
  have h2 : (B.den:ℚ)*B=(A.den:ℚ)*Q := by rw [Rat.den_mul_eq_num,hq];push_cast;rfl
  have ha : (A.den:ℤ)≠0 := by exact_mod_cast A.den_pos.ne'
  have hb : (B.den:ℤ)≠0 := by exact_mod_cast B.den_pos.ne'
  have hm : P*Q=m := by
    have ht : (P:ℚ)*Q=m := by
      apply mul_left_cancel₀ (show (A.den:ℚ)*B.den≠0 from mul_ne_zero
        (by exact_mod_cast ha) (by exact_mod_cast hb))
      rw [←he]
      linear_combination -(B.den:ℚ)*B*h1-(B.den:ℚ)*P*h2
    exact_mod_cast ht
  obtain ⟨t,hr,hg,ht,htb,htc⟩ := lift (P:=P) (Q:=Q) hb ha (by push_cast;exact h1)
    (by push_cast;exact h2) (by rw [hm];exact den_dvd he' hk')
    (by rw [hm];exact den_dvd he hk) hk
  refine ⟨t,hr,hg,ht,htb,htc,?_⟩
  rw [htb,htc,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    (den_coprime he).lcm_eq_mul,mul_comm]

theorem image :
    (∃ t : Table, t.Regular ∧ t.Good s k ∧ t.Chart A B) ↔
      (∃ m : ℤ, A*B=m) ∧ A*B*(2*s-A-B)=k := by
  constructor
  · rintro ⟨t,hr,hg,hc⟩
    exact ⟨⟨t.P*t.Q,t.chart_product hr hc⟩,t.chart_level hr hc hg⟩
  rintro ⟨⟨m,he⟩,hk⟩
  obtain ⟨t,hr,hg,ht,_⟩ := minimal he hk
  exact ⟨t,hr,hg,ht⟩

#print axioms lift
#print axioms minimal
#print axioms image
end ThreeCubesResearch.ID.Basis
