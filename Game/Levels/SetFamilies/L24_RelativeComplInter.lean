import Game.Topics.SetFamilies

World "SetFamilies"
Level 24
Title "全体集合 U に関する De Morgan：共通部分を除く場合"

Introduction "
第23問で U から除いた和集合を共通部分に替えると、添字の条件はどう変わるでしょうか。順方向では、反例となる添字がないと仮定して矛盾を導きます。第22問と同じく古典論理に依存しますが、今回は `by_contra` を二度使って証明します。
"

/-- 全体集合 U に関する De Morgan：共通部分を除く場合。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  Hint "U に属するという条件を保ちながら、左右の所属条件を比較します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "全添字での所属が破れることと、ある添字で差集合に入ることを互いに導きます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず U に属するが相対的な共通部分には入らないと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "U への所属と、共通部分に入らないという条件に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hu, hn⟩`"
  rcases h with ⟨hu, hn⟩
  Hint "相対的な和集合が要求する U への所属を先に満たします。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "求める添字が存在しないと仮定し、矛盾を示しましょう。"
  Hint (hidden := true) "入力例　`by_contra hne`"
  by_contra hne
  Hint (strict := true) "共通部分への非所属が既にあります。そこへの所属を示せば矛盾になります。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hn}`"
  apply hn
  Hint "U への所属を使い、残る全称条件を示します。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "全称条件なので、任意の添字を受け取ります。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "この添字の集合に属さないと仮定して、矛盾を導きましょう。"
  Hint (hidden := true) "入力例　`by_contra hi`"
  by_contra hi
  Hint "この添字と U への所属、集合への非所属を組にすれば、存在しないと仮定した証拠が得られます。"
  Hint (hidden := true) "入力例　`exact {hne} ⟨{i}, {hu}, {hi}⟩`"
  exact hne ⟨i, hu, hi⟩
  Hint "今度は U の中でどれかの差集合に入っていると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "U への所属は一つだけ残し、失敗する添字とその非所属を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hu, i, _, hi⟩`"
  rcases h with ⟨hu, i, _, hi⟩
  Hint "残すのは相対的な共通部分には属さないという条件だけです。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "仮に相対的な共通部分に入れば、すべての添字で所属が成立します。"
  Hint (hidden := true) "入力例　`intro hall`"
  intro hall
  Hint "先ほど見つけた添字だけを選ぶと、共通部分が要求する所属と非所属が衝突します。"
  Hint (hidden := true) "入力例　`exact {hi} ({hall}.2 {i})`"
  exact hi (hall.2 i)

NewTheorem TextII.relativeComplUnion

Conclusion "
### 証明を振り返る
U に属し、相対的な共通部分には入らない元を考えます。どの差集合にも入らないと仮定すると、任意の添字で元が A i に属さないとした場合に矛盾します。そこで各 A i への所属が得られ、U への所属と合わせて相対的な共通部分に入ってしまいます。この順方向は `by_contra` で排中律を使います。逆向きは与えられた反例から直接矛盾を導くので不要です。添字が空なら、どちらも空集合になります。
"
