import Game.Topics.OrderRelations

World "OrderRelations"
Level 15
Title "二つの真部分集合を比べる"

Introduction "
第14問の極大元は、ほかの真部分集合をすべて含むのでしょうか。今度は 2 を除いた集合を左辺に置きます。包含を否定するには、どちらにだけ属する元を探せばよいでしょうか。
"

/-- 二つの真部分集合を比べる。 -/
Statement : ¬ (TextII.X3 \ {2} ⊆ TextII.X3 \ {3}) := by
  Hint "包含が成り立つと仮定し、左辺の元を右辺へ移せるようにします。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "左辺に残り、右辺では取り除かれるのはどの数ですか。その数が左辺に属することを示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : (3 : ℕ) ∈ TextII.X3 \\ \{2} := by norm_num [TextII.X3]`"
  have hx : (3 : ℕ) ∈ TextII.X3 \ {2} := by norm_num [TextII.X3]
  Hint (strict := true) "仮定した包含に今の所属を渡して、同じ数が右辺にも属することを導きましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hy := {h} {hx}`"
  have hy := h hx
  Hint "右辺への所属の第二成分は、取り除いた一点集合に入らないという主張です。等号からその一点集合への所属を作って矛盾を示しましょう。"
  Hint (hidden := true) "入力例　`exact {hy}.2 (Set.mem_singleton_iff.mpr rfl)`"
  exact hy.2 (Set.mem_singleton_iff.mpr rfl)

Conclusion "
### 紙の証明
例えば 3 は `{1, 3}` の元ですが、`{1, 2}` の元ではありません。よって前者は後者に含まれません。包含を否定するには、左に属して右に属さない元が一つあれば十分です。
"
