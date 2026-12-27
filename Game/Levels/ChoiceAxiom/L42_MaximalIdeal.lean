import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 42
Title "Zorn の補題で極大イデアルを得る"

Introduction "
第28問の三元集合と違い、真のイデアル全体が有限とは限りません。それでも第41問で用意できたものは何でしょうか。

目標の `Maximal TextII.ProperIdeal M` は、`M` が真のイデアルであり、真のイデアルのまま厳密に大きくできないことを表します。
"

/-- Zorn の補題で極大イデアルを得る。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  Hint "第28問の `zorn_le₀` を今度は真のイデアル全体に適用します。"
  Hint (hidden := true) "入力例　`apply zorn_le₀ (TextII.properIdeals : Set (Set {R}))`"
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  Hint "空の鎖を含めた上界の条件には、第41問の定理を渡せます。"
  Hint (hidden := true) "入力例　`exact TextII.idealChainBound`"
  exact TextII.idealChainBound

NewTheorem TextII.maximalProperIdeal
DisabledTheorem TextII.maximalProperIdeal

Conclusion "
### 紙の証明
単位元を持つ非自明な可換環で、真のイデアル全体を包含で順序付けます。非空の鎖には合併を、空の鎖には零イデアルを上界として取れます。したがって Zorn の補題により極大元が存在します。これが極大イデアルです。第28問の有限例は直接調べられましたが、すべての非自明な可換環についてのこの主張は、ZF 上で選択公理と同値です。

### 紙で考える課題
第28問の極大元を、第26問を使って Zorn の補題なしで求めてください。第42問でも同じ議論ができるのは、例えばどんな環でしょうか。任意の非自明な可換環での主張と、一つの環で例を挙げることを区別し、選択公理の役割を比べましょう。
"
