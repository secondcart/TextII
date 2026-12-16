import Game.Topics.SetOperations

World "SetOperations"
Level 16
Title "分配法則：和集合が外側"

Introduction "
分配法則の第二式。このゲームの構成的な別証明を採用します。与えられた選言を分解すれば、一般の排中律を利用する必要はありません。
"

/-- 分配法則：和集合が外側。 -/
Statement {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  Hint (strict := true) "外側が和集合の分配法則です。任意の元を固定し、左右の所属条件を比べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "和集合では一方の所属、共通部分では両方の所属を要求する論理式にします。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_inter_iff, Set.mem_union]`"
  simp only [Set.mem_inter_iff, Set.mem_union]
  Hint (strict := true) "片方の選言から二つの選言を作る向きと、その逆を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "A に属するか、B と C の両方に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "A に入る場合と、B と C の共通部分に入る場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ha | ⟨hb, hc⟩`"
  rcases h with ha | ⟨hb, hc⟩
  Hint (strict := true) "A に入るなら、二つの和集合のいずれにも左側から入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Or.inl {ha}, Or.inl {ha}⟩`"
  exact ⟨Or.inl ha, Or.inl ha⟩
  Hint (strict := true) "B と C に入るなら、二つの和集合にそれぞれ右側から入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Or.inr {hb}, Or.inr {hc}⟩`"
  exact ⟨Or.inr hb, Or.inr hc⟩
  Hint (strict := true) "逆に、二つの和集合の両方に入ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "A または B への所属と、A または C への所属を別々に取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hab, hac⟩`"
  rcases h with ⟨hab, hac⟩
  Hint (strict := true) "最初の和集合に、A と B のどちらから入ったかを調べます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ha | hb`"
  rcases hab with ha | hb
  Hint (strict := true) "A から入った場合は、目標の和集合にも直接左側から入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {ha}`"
  exact Or.inl ha
  Hint (strict := true) "B から入った場合、さらに二つ目の和集合で A と C のどちらに属するかを調べます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hac} with ha | hc`"
  rcases hac with ha | hc
  Hint (strict := true) "ここで A への所属が得られれば、やはり左の候補を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {ha}`"
  exact Or.inl ha
  Hint (strict := true) "最後は B と C がそろいます。二つを組にして右の共通部分に入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr ⟨{hb}, {hc}⟩`"
  exact Or.inr ⟨hb, hc⟩

Conclusion "
### 紙の証明
x が A に入れば二つの和集合の両方に入ります。B と C に入る場合も同じです。逆に両方の和集合に入るとき、A に入らないなら B と C の両方に入る必要があります。
"
