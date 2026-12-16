import Game.Topics.SetFamilies

World "SetFamilies"
Level 23
Title "全体集合 U に関するDe Morgan：第一式"

Introduction "
任意の全体集合 U を明示します。両辺に U への所属を残します。relUnion と relInter が U への所属を要求するので、各 A i ⊆ U を追加仮定にする必要はありません。
"

/-- 全体集合 U に関するDe Morgan：第一式。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  Hint (strict := true) "相対的な和集合と共通部分では、U に属する条件がどこに残るかを元ごとに調べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "U の中で和集合から外れることと、各差集合すべてに入ることを互いに導きます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず U の中で相対的な和集合から外れていると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "U への所属と、相対的な和集合への非所属を別々に取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hu, hn⟩`"
  rcases h with ⟨hu, hn⟩
  Hint (strict := true) "右辺の外側にある U への所属を先に満たします。次はすべての添字に関する条件です。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "どの差集合にも入ることを示すため、任意の添字を一つ固定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "個々の差集合でも U への所属が必要です。これを使い、非所属だけを残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "固定した添字の集合に入ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hi`"
  intro hi
  Hint (strict := true) "U への所属と、この添字での所属があれば、相対的な和集合に入れてしまいます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} ⟨{hu}, ⟨{i}, {hi}⟩⟩`"
  exact hn ⟨hu, ⟨i, hi⟩⟩
  Hint (strict := true) "逆に、U に属し、どの添字の差集合にも入るとします。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "U への所属と、任意の添字を与えると使える条件とを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hu, hall⟩`"
  rcases h with ⟨hu, hall⟩
  Hint (strict := true) "左の差集合に必要な U への所属は分かっています。残るのは相対的な和集合への非所属です。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "仮に相対的な和集合へ入るとします。"
  Hint (hidden := true) (strict := true) "入力例　`intro hex`"
  intro hex
  Hint (strict := true) "U に属することは既知です。ここで必要なのは添字一つとその集合への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hex} with ⟨_, i, hi⟩`"
  rcases hex with ⟨_, i, hi⟩
  Hint (strict := true) "その添字で差集合の条件を使うと、第二成分がいまの所属を否定します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hall} {i}).2 {hi}`"
  exact (hall i).2 hi

NewTheorem TextII.complIInter

Conclusion "
### 証明を振り返る
U 内で和集合から外れるには、どの添字でも元がその集合に入らないことが必要十分です。U への所属を外側に残すので、添字が空でも両辺は U になります。
"
