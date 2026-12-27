import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 36
Title "合併が環の元による乗法で閉じる理由"

Introduction "
第35問では二つの所属先を比べました。積 `r * a` で `r` が環の任意の元なら、イデアルはいくつ必要でしょうか。
"

/-- 合併が環の元による乗法で閉じる理由。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  Hint (strict := true) "積のうち、合併に入っていると分かる因子の所属先を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {ha} with ⟨J, hJ, haJ⟩`"
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  Hint "`{hP} {J} {hJ}` の `.2.2.1` で乗法の閉性を使い、同じ所属先を証人にします。"
  Hint (hidden := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{J}, {hJ}, ({hP} {J} {hJ}).2.2.1 {r} {a} {haJ}⟩`"
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩

NewTheorem TextII.idealUnionMul
DisabledTheorem TextII.idealUnionMul

Conclusion "
### 証明を振り返る
`a` が属するイデアルを一つ取れば、`r` がそのイデアルに入るかどうかにかかわらず `r * a` も入ります。したがってこの段階では鎖の仮定を使いません。
"
