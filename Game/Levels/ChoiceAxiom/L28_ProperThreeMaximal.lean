import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 28
Title "Zorn の補題で真部分集合の極大元を得る"

Introduction "
第27問でどの鎖にも上界を与えました。Zorn の補題を使うと、鎖を一つに固定せず、真部分集合の族全体で何が言えるでしょうか。

`zorn_le₀` は、空の鎖を含めて調べ、上界をもとの族の中に取る形の定理です。
"

/-- Zorn の補題で真部分集合の極大元を得る。 -/
Statement : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  Hint "上界を取る対象の全体 `TextII.properThree` を `zorn_le₀` に渡します。"
  Hint (hidden := true) "入力例　`apply zorn_le₀ TextII.properThree`"
  apply zorn_le₀ TextII.properThree
  Hint "残った条件は、第27問で空の鎖まで含めて証明しました。"
  Hint (hidden := true) "入力例　`exact TextII.properChainBound`"
  exact TextII.properChainBound

NewTheorem zorn_le₀ TextII.properThreeMaximal
DisabledTheorem TextII.properThreeMaximal

Conclusion "
### 証明を振り返る
三元集合の真部分集合のうち、二元集合はどれも極大です。互いに比較できないので、最大元はありません。ここでは Zorn の補題を練習しましたが、この有限例の存在は第26問と第23問だけでも示せます。
"
