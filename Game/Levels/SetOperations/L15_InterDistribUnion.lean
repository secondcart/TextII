import Game.Topics.SetOperations

World "SetOperations"
Level 15
Title "分配法則：共通部分が外側"

Introduction "
外側が共通部分の分配法則です。A への所属という共通条件を、B と C のどちらかに属する場合に配ります。逆向きでは何を取り出せばよいでしょうか。
"

/-- 分配法則：共通部分が外側。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  Hint "二集合の等式を、任意の元の所属条件の同値に直します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "共通部分を「かつ」、和集合を「または」と読んで論理式に直します。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_inter_iff, Set.mem_union]`"
  simp only [Set.mem_inter_iff, Set.mem_union]
  Hint "A への所属を二つの候補に配る向きと、共通の条件として取り出す向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず左側に入ると仮定します。最も外側は共通部分です。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "A への所属と、B か C に入るという条件を分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨ha, hbc⟩`"
  rcases h with ⟨ha, hbc⟩
  Hint "B に入る場合と C に入る場合で、右辺で選ぶ集合が変わります。"
  Hint (hidden := true) "入力例　`rcases {hbc} with hb | hc`"
  rcases hbc with hb | hc
  Hint "B に入る枝では、A と B の共通部分を選べます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "A に属する証明と、場合分けで得た {hb} を組にして、選んだ共通部分に入れましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩
  Hint "C に入る枝では、A と C の共通部分を選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  -- 第8手と共通のヒント（変数名はゴールに合わせて表示）
  exact ⟨ha, hc⟩
  Hint "今度は、和集合になっている右辺から出発します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "どちらの共通部分に属するかで分け、それぞれ二つの所属を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨ha, hb⟩ | ⟨ha, hc⟩`"
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  Hint "最初の枝では A に属し、B の側から内側の和集合に入れます。"
  Hint (hidden := true) "入力例　`exact ⟨{ha}, Or.inl {hb}⟩`"
  exact ⟨ha, Or.inl hb⟩
  Hint "次の枝では A への所属は変わらず、C から内側の和集合に入れます。"
  Hint (hidden := true) "入力例　`exact ⟨{ha}, Or.inr {hc}⟩`"
  exact ⟨ha, Or.inr hc⟩

Conclusion "
### 紙の証明
x が A に属し、さらに B または C に属するとします。B の場合は A と B の共通部分に、C の場合は A と C の共通部分に属します。逆に右辺のどちらの共通部分に入っても、A への所属と B または C への所属が得られます。両方向とも与えられた選言を分けるだけで、排中律は不要です。
"
