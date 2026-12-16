import Game.Topics.SetFamilies

World "SetFamilies"
Level 24
Title "全体集合 U に関するDe Morgan：第二式"

Introduction "
第一式と同様に全体集合 U を保持します。順方向では「すべての A i に属するわけではない」ことから反例の添字を得ます。
"

/-- 全体集合 U に関するDe Morgan：第二式。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  Hint (strict := true) "U に属するという条件を保ちながら、左右の所属条件を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "全添字での所属が破れることと、ある添字で差集合に入ることを互いに導きます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず U に属するが相対的な共通部分には入らないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "U への所属と、共通部分に入らないという条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hu, hn⟩`"
  rcases h with ⟨hu, hn⟩
  Hint (strict := true) "相対的な和集合が要求する U への所属を先に満たします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "もし全添字で所属が成立すれば、U への所属と組にして共通部分に入れます。よって全称命題は偽です。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : ¬ (∀ i, {x} ∈ {A} i) := fun hall => {hn} ⟨{hu}, hall⟩`"
  have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩
  Hint (strict := true) "全称の否定から、実際に所属が失敗する添字を一つ取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.notAll (fun i => {x} ∈ {A} i)).mp {hbad} with ⟨i, hi⟩`"
  rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩
  Hint (strict := true) "その添字で U への所属と個別の非所属がそろうので、差集合に入ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{i}, {hu}, {hi}⟩`"
  exact ⟨i, hu, hi⟩
  Hint (strict := true) "今度は U の中でどれかの差集合に入っていると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "U への所属は一つだけ残し、失敗する添字とその非所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hu, i, _, hi⟩`"
  rcases h with ⟨hu, i, _, hi⟩
  Hint (strict := true) "残すのは相対的な共通部分には属さないという条件だけです。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "仮に相対的な共通部分に入れば、すべての添字で所属が成立します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hall`"
  intro hall
  Hint (strict := true) "先ほど見つけた添字だけを選ぶと、共通部分が要求する所属と非所属が衝突します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hi} ({hall}.2 {i})`"
  exact hi (hall.2 i)

NewTheorem TextII.relativeComplUnion

Conclusion "
### 証明を振り返る
U に属し、すべての集合に属するわけではないということは、ある添字で U 内の補集合に入るということです。添字が空なら、どちらも空集合になります。
"
