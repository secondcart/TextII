import Game.Topics.SetFamilies

World "SetFamilies"
Level 23
Title "全体集合 U に関する De Morgan：和集合を除く場合"

Introduction "
任意の全体集合 U を明示し、両辺に U への所属を残します。`TextII.relUnion` と `TextII.relInter` が U への所属を要求するので、各 A i ⊆ U という追加仮定は不要です。

ここで関数を作る構文 `fun i => U \\ A i` を導入します。これは添字 i を受け取って集合 `U \\ A i` を返す関数、つまり各集合を U 内の補集合に取り替えた新しい集合族です。i は束縛変数です。例えば `fun t : ℝ => ({t} : Set ℝ)` は t に一点集合を対応させる関数です。今回はゴールの式を読むための構文で、証明はこれまでのタクティクで進めます。

ゴールに `(fun i => U \\ A i) i` と表示されたら、関数に添字 i を代入した `U \\ A i` と同じ意味です。第24問でも同じ表示が現れます。
"

/-- 全体集合 U に関する De Morgan：和集合を除く場合。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  Hint "相対的な和集合と共通部分では、U に属する条件がどこに残るかを元ごとに調べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "U の中で和集合から外れることと、各差集合すべてに入ることを互いに導きます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず U の中で相対的な和集合から外れていると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "U への所属と、相対的な和集合への非所属を別々に取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hu, hn⟩`"
  rcases h with ⟨hu, hn⟩
  Hint "右辺の外側にある U への所属を先に満たします。次はすべての添字に関する条件です。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "どの差集合にも入ることを示すため、任意の添字を一つ固定します。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "個々の差集合でも U への所属が必要です。これを使い、非所属だけを残します。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "固定した添字の集合に入ると仮定します。"
  Hint (hidden := true) "入力例　`intro hi`"
  intro hi
  Hint "U への所属と、この添字での所属があれば、相対的な和集合に入れてしまいます。"
  Hint (hidden := true) "入力例　`exact {hn} ⟨{hu}, ⟨{i}, {hi}⟩⟩`"
  exact hn ⟨hu, ⟨i, hi⟩⟩
  Hint "逆に、U に属し、どの添字の差集合にも入るとします。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "U への所属と、任意の添字を与えると使える条件とを取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hu, hall⟩`"
  rcases h with ⟨hu, hall⟩
  Hint "左の差集合に必要な U への所属は分かっています。残るのは相対的な和集合への非所属です。"
  Hint (hidden := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint "仮に相対的な和集合へ入るとします。"
  Hint (hidden := true) "入力例　`intro hex`"
  intro hex
  Hint "U に属することは既知です。ここで必要なのは添字一つとその集合への所属です。"
  Hint (hidden := true) "入力例　`rcases {hex} with ⟨_, i, hi⟩`"
  rcases hex with ⟨_, i, hi⟩
  Hint "その添字で差集合の条件を使うと、第二成分がいまの所属を否定します。"
  Hint (hidden := true) "入力例　`exact ({hall} {i}).2 {hi}`"
  exact (hall i).2 hi

NewTheorem TextII.complIInter

Conclusion "
### 証明を振り返る
U 内で和集合から外れるには、どの添字でも元がその集合に入らないことが必要十分です。U への所属を外側に残すので、添字が空でも両辺は U になります。第21問と同じく、排中律は不要です。
"
