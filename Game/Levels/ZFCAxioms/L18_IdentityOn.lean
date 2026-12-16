import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 18
Title "置換の準備：各入力で一意に定まる"

Introduction "
入力ごとに値がただ一つ決まる関係を考えます。置換は、ある集合の元に対応する値全体が再び集合になるという原理です。

ここで示すのは `∀ (x : U), E x A → ∃! y, y = x` です。
"

/-- 置換の準備：各入力で一意に定まる。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  Hint (strict := true) "{A} の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "各入力について恒等対応の一意存在が成立します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.identityUnique {x}`"
  exact TextII.identityUnique x

NewTheorem TextII.identityUnique

Conclusion "
### 証明を振り返る
任意の入力に対して恒等対応の出力は一つに決まります。したがって A の各元に制限しても、置換に必要な条件を満たします。
"
