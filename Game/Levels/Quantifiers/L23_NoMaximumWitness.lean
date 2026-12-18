import Game.Topics.Quantifiers

World "Quantifiers"
Level 23
Title "発展：正の自然数には最大元がない"

Introduction "
第22問の右辺を実際に証明しましょう。画面の `↑m > ↑n` は、正の自然数の値どうしの比較 `m.val > n.val` です。

証人 `m` を作るには、自然数の値と、それが正である証明が必要です。さらに、その値がもとの数より大きいことを示しましょう。
"

/-- 発展：正の自然数には最大元がない。 -/
Statement : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  Hint "より大きい数を作るため、任意の正の自然数を一つ取ります。"
  Hint (hidden := true) "入力例　`intro n`"
  intro n
  Hint (strict := true) "与えられた数のすぐ次の自然数を考えましょう。証人を組み立てるため、まずその値が正であることに名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : 0 < {n}.val + 1 := Nat.zero_lt_succ {n}.val`"
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  Hint "候補の値と正である証明を組にします。その候補を元の数と比べる条件が残ります。"
  Hint (hidden := true) "入力例　`refine ⟨⟨{n}.val + 1, {hm}⟩, ?_⟩`"
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  Hint "画面の `↑{n}` は `{n}.val` と入力できます。いま作った組から値を取り出すと、どんな不等式になりますか。"
  Hint (hidden := true) "入力例　`change {n}.val + 1 > {n}.val`"
  change n.val + 1 > n.val
  Hint "自然数に 1 を加えると、元の数より必ず大きくなります。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem Nat.zero_lt_succ

Conclusion "
### 証明を振り返る
正の自然数 `n` の次の数も正で、`n` より大きいので、`n` は最大元になれません。

`⟨n.val + 1, hm⟩` の値は `n.val + 1` です。そこで `change n.val + 1 > n.val` と書くと、組から値を取り出した後の不等式をそのまま扱えます。
"
