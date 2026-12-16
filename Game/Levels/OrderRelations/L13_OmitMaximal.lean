import Game.Topics.OrderRelations
open scoped Classical

World "OrderRelations"
Level 13
Title "一点を除いた真部分集合は極大"

Introduction "
包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

真部分集合をさらに大きくすると、除いた元を加えることになり X 自身になってしまいます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 一点を除いた真部分集合は極大。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  Hint (strict := true) "先ほどの真部分集合性を再利用します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.omitProper {X} {a} {ha}, ?_⟩`"
  refine ⟨TextII.omitProper X a ha, ?_⟩
  Hint (strict := true) "真に大きい真部分集合 T があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "T と真部分集合性・包含・非等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨T, hT, hsub, hne⟩`"
  rcases h with ⟨T, hT, hsub, hne⟩
  Hint (strict := true) "差集合と {T} の等号を示せば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hne}`"
  apply hne
  Hint (strict := true) "逆向きの包含を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm {hsub}`"
  apply Set.Subset.antisymm hsub
  Hint (strict := true) "{T} の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{T} は {X} の部分集合なので第一条件が成立します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hT}.1 {hx}, ?_⟩`"
  refine ⟨hT.1 hx, ?_⟩
  Hint (strict := true) "{x} が {a} の一点集合に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hxa`"
  intro hxa
  Hint (strict := true) "一点集合への所属を等号にします。途中で使う `{x} = {a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = {a} := Set.mem_singleton_iff.mp {hxa}`"
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  Hint (strict := true) "{x} を {a} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "{T} = {X} を示せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hT}.2`"
  apply hT.2
  Hint (strict := true) "{X} が {T} に含まれることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm {hT}.1`"
  apply Set.Subset.antisymm hT.1
  Hint (strict := true) "{X} の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "除いた元 {a} かどうかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hyEq : {y} = {a}`"
  by_cases hyEq : y = a
  Hint (strict := true) "{y} が {a} に等しいという仮定を、目標の中で使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hyEq}]`"
  rw [hyEq]
  Hint (strict := true) "{a} は {T} に属するという仮定があります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "{a} でなければ差集合から {T} への包含を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hsub}`"
  apply hsub
  Hint (strict := true) "{X} への所属と一点集合への非所属を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hy}, fun h => {hyEq} (Set.mem_singleton_iff.mp h)⟩`"
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩

NewTheorem TextII.omitProper

Conclusion "
### 証明を振り返る
a を取り除いた集合を X の中でさらに広げるには、a を戻すしかありません。すると X 全体になるので、真部分集合の中では極大です。
"
