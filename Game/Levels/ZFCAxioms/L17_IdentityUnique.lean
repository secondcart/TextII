import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 17
Title "置換の準備：恒等対応の一意存在"

Introduction "
入力ごとに値がただ一つ決まる関係を考えます。置換は、ある集合の元に対応する値全体が再び集合になるという原理です。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 置換の準備：恒等対応の一意存在。 -/
Statement {U : Type*} (x : U) : ∃! y : U, y = x := by
  Hint (strict := true) "証人 {x} と条件の証明を与え、一意性を残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{x}, rfl, ?_⟩`"
  refine ⟨x, rfl, ?_⟩
  Hint (strict := true) "条件を満たす別の対象を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "{y} = {x} が仮定にあります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hy}`"
  exact hy

Conclusion "
### 証明を振り返る
x に対し y = x という条件を課すと、x 自身が答えであり、ほかの候補も x に等しくなります。これで存在と一意性がそろいます。
"
