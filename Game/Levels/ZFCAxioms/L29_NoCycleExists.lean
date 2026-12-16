import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 29
Title "二元循環を持つ対象の不存在"

Introduction "
正則性公理によれば、空でない集合 C には、C と元を一つも共有しない元があります。所属をたどって元の場所に戻れるとしたら、この性質と両立するでしょうか。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 二元循環を持つ対象の不存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  Hint (strict := true) "循環する二つの対象が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの証人と連言の証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, y, hxy⟩`"
  rcases h with ⟨x, y, hxy⟩
  Hint (strict := true) "この問題の結果に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.noTwoCycle {E} {hPair} {hFound} {x} {y} {hxy}`"
  exact TextII.noTwoCycle E hPair hFound x y hxy

NewTheorem TextII.noTwoCycle

Conclusion "
### 証明を振り返る
x と y が互いに属し合うと、対 {x, y} のどちらを選んでもその中に対の元が見つかります。正則性が求める元を選べないので矛盾です。
"
