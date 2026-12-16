import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 37
Title "鎖の合併：1を含まない"

Introduction "
可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

1 を含むイデアル J が存在します。
"

/-- 鎖の合併：1を含まない。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  Hint (strict := true) "1 が合併に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h1`"
  intro h1
  Hint (strict := true) "1 を含むイデアル J が存在します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {h1} with ⟨J, hJ, h1J⟩`"
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  Hint (strict := true) "{J} が真のイデアルであることに矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hP} {J} {hJ}).2.2.2 {h1J}`"
  exact (hP J hJ).2.2.2 h1J

NewTheorem TextII.idealUnionMul

Conclusion "
### 証明を振り返る
合併に 1 が属せば、鎖のどれか一つが 1 を含むことになります。どのイデアルも真であるため、これは起こりません。
"
