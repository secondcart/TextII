import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 37
Title "合併に単位元が入らない理由"

Introduction "
一つ一つのイデアルは真でも、全部を合わせたところで初めて 1 が入ることはあるでしょうか。
"

/-- 合併に単位元が入らない理由。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  Hint "単位元が合併に入ると仮定します。"
  Hint (hidden := true) "入力例　`intro h1`"
  intro h1
  Hint (strict := true) "合併の所属条件を開き、単位元を含む集合を特定します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_sUnion.mp {h1} with ⟨J, hJ, h1J⟩`"
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  Hint "`{hP}` の与える四つの条件のうち、最後の条件とぶつかります。"
  Hint (hidden := true) "入力例　`exact ({hP} {J} {hJ}).2.2.2 {h1J}`"
  exact (hP J hJ).2.2.2 h1J

NewTheorem TextII.idealUnionNotOne
DisabledTheorem TextII.idealUnionNotOne

Conclusion "
### 証明を振り返る
合併に 1 があれば、もとの族のどこか一つにも 1 が入ります。これはそのイデアルが真であることに反します。合併に元が入るための存在条件だけで十分です。
"
