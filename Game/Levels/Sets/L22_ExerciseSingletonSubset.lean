import Game.Topics.Sets

World "Sets"
Level 22
Title "一点集合は部分集合"

Introduction "
一点集合は A の元ではありませんが、その唯一の元である数1は A の元です。所属と包含を区別します。
"

/-- 一点集合は部分集合。 -/
Statement : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  Hint "左側から元を一つ取ります。目標はその元が `mixedA` に属することです。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "左側の一元集合に入るという条件を、数 1 の符号との等号に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_singleton_iff] at {hx}`"
  rw [Set.mem_singleton_iff] at hx
  Hint "その等号で元を数 1 の符号に置き換えましょう。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "第20問と同じ所属の証明に戻りました。まず集合の定義を開きましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.mixedA`"
  unfold TextII.mixedA
  Hint "第20問を思い出し、所属を等号の選言に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "どちらの候補と一致しますか。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "選んだ等号を閉じましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
一点集合の任意の元 x を取ると、x は数 1 の符号に等しくなります。1 の記号は第20問で示したように元の集合に属するので、x も属します。一点集合を表す符号そのものが元になるかどうかは、第21問で調べました。
"
