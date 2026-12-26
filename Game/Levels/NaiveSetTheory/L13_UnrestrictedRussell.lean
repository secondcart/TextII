import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 13
Title "無制限な内包に Russell の条件を使う"

Introduction "
第12問で存在を否定した対象まで、どんな原理を仮定すると作れてしまうでしょうか。

`TextII.Unrestricted E` は、任意の述語 `P : U → Prop` に対して `∀ x, E x R ↔ P x` を満たす対象 `R` があるという仮定です。述語全体を量化した教材用の高階の表現です。一階の公理図式そのものではありません。
"

/-- 無制限な内包に Russell の条件を使う。 -/
Statement {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  Hint "`{h}` に渡すのは対象ではなく条件です。`x` の自己所属を否定する述語を `fun` で書いてみましょう。"
  Hint (hidden := true) "入力例　`exact {h} (fun x => ¬ {E} x x)`"
  exact h (fun x => ¬ E x x)

NewDefinition TextII.Unrestricted

NewTheorem TextII.unrestrictedGivesRussell
DisabledTheorem TextII.unrestrictedGivesRussell

Conclusion "
### 証明を振り返る
`fun x => ¬ E x x` は各 `x` に命題を対応させる関数です。この条件を指定すると、仮定 `h` が返す存在命題は、ちょうど Russell の条件を満たす対象の存在です。
"
