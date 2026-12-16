import Game.Topics.Quantifiers

World "Quantifiers"
Level 23
Title "発展：自然数には最大元がない"

Introduction "
第22問で作った否定文は真です。正の自然数は値と正である証明の組なので、n+1 を選ぶには正であることも示します。
"

/-- 発展：自然数には最大元がない。 -/
Statement : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  Hint (strict := true) "より大きい数を作るため、任意の正の自然数を一つ取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n`"
  intro n
  Hint (strict := true) "元の値に 1 を足した数を使います。正の自然数の型に入れるため、先に正であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : 0 < {n}.val + 1 := Nat.zero_lt_succ {n}.val`"
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  Hint (strict := true) "候補の値と正である証明を組にします。その候補を元の数と比べる条件が残ります。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨⟨{n}.val + 1, {hm}⟩, ?_⟩`"
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  Hint (strict := true) "組の値だけを取り出すと、比べるのは元の値に 1 を足した数と元の値です。"
  Hint (hidden := true) (strict := true) "入力例　`change {n}.val + 1 > {n}.val`"
  change n.val + 1 > n.val
  Hint (strict := true) "自然数に 1 を加えると、元の数より必ず大きくなります。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem Nat.zero_lt_succ

Conclusion "
### 証明を振り返る
正の自然数 n から n+1 を作ると、それも正で n より大きいので n は最大になれません。Lean では、候補が正である証明は候補自身に含め、n より大きい証明をその外に添えます。
"
