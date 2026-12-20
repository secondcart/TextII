import Game.Topics.OrderRelations

World "OrderRelations"
Level 13
Title "一点を除いた真部分集合は極大"

Introduction "
第12問の `X \\ {a}` を含む真部分集合 T を考えます。T が a まで含んでいたら、X のどの元が T から漏れるでしょうか。

`X ⊆ T` を示す際に、任意の元 y が a と等しいかどうかを `by_cases` で分けます。ここで排中律を使います。
"

/-- 一点を除いた真部分集合は極大。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  Hint "先ほどの真部分集合性を再利用します。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.omitProper {X} {a} {ha}, ?_⟩`"
  refine ⟨TextII.omitProper X a ha, ?_⟩
  Hint "真に大きい真部分集合 T があると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "T と真部分集合性・包含・非等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨T, hT, hsub, hne⟩`"
  rcases h with ⟨T, hT, hsub, hne⟩
  Hint (strict := true) "差集合と {T} の等号を示せば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hne}`"
  apply hne
  Hint "逆向きの包含を示します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm {hsub}`"
  apply Set.Subset.antisymm hsub
  Hint "{T} の任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "{T} は {X} の部分集合なので第一条件が成立します。"
  Hint (hidden := true) "入力例　`refine ⟨{hT}.1 {hx}, ?_⟩`"
  refine ⟨hT.1 hx, ?_⟩
  Hint "{x} が {a} の一点集合に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hxa`"
  intro hxa
  Hint (strict := true) "{x} を {a} に置き換えるために、一点集合への所属を等号に直しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = {a} := Set.mem_singleton_iff.mp {hxa}`"
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  Hint "{x} を {a} に置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "{T} = {X} を示せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hT}.2`"
  apply hT.2
  Hint "{X} が {T} に含まれることを示します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm {hT}.1`"
  apply Set.Subset.antisymm hT.1
  Hint "{X} の任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "除いた元 {a} かどうかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hyEq : {y} = {a}`"
  by_cases hyEq : y = a
  Hint "{y} が {a} に等しいという仮定を、目標の中で使います。"
  Hint (hidden := true) "入力例　`rw [{hyEq}]`"
  rw [hyEq]
  Hint "{a} は {T} に属するという仮定があります。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "{a} でなければ差集合から {T} への包含を使います。"
  Hint (hidden := true) "入力例　`apply {hsub}`"
  apply hsub
  Hint "{y} が {X} に入ることは分かっています。あとは、除いた一点集合に入らないことを示しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{hy}, ?_⟩`"
  refine ⟨hy, ?_⟩
  Hint "{y} がその一点集合に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "一点集合への所属を等号に直すと、今の場合の仮定に反します。"
  Hint (hidden := true) "入力例　`exact {hyEq} (Set.mem_singleton_iff.mp {h})`"
  exact hyEq (Set.mem_singleton_iff.mp h)

NewTheorem TextII.omitProper

Conclusion "
### 証明を振り返る
`X \\ {a}` を含む真部分集合 T を取ります。もし a も T に入れば、X の任意の元 y は、a なら仮定から、a と異なれば包含から T に入ります。すると `T = X` となり矛盾します。したがって T は a を含まず、`X \\ {a}` と一致します。`y = a` かどうかを分けるところで排中律を使いました。
"
