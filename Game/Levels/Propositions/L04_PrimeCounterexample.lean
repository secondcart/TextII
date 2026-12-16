import Game.Topics.Propositions

World "Propositions"
Level 4
Title "反例：「すべての素数は奇数である」を否定する"

Introduction "
素数は1より大きく、正の約数が1と自分自身だけの自然数です。2は素数ですが奇数ではありません。
`Nat.Prime n` は n が素数、`Odd n` は n が奇数という命題です。自然数の奇数は `n = 2 * k + 1`（k は自然数）と表せます。
全称命題の偽性は、一つの反例で示せます。今回は2を使いましょう。`Nat.prime_two` は2の素数性を証明する既知の定理です。
"

/-- 反例：「すべての素数は奇数である」を否定する。 -/
Statement : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  Hint (strict := true) "すべての素数が奇数だと仮定します。偶数でもある素数が一つ見つかれば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "反例は 2 です。まず、2 が素数であることを既知の定理から確保しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : Nat.Prime 2 := by exact Nat.prime_two`"
  have hp : Nat.Prime 2 := by exact Nat.prime_two
  Hint (strict := true) "仮定はどの自然数にも使えます。2 を代入し、いま確かめた素数性を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have ho : Odd (2 : ℕ) := {h} 2 {hp}`"
  have ho : Odd (2 : ℕ) := h 2 hp
  Hint (strict := true) "2 が奇数なら、ある自然数の二倍に 1 を足すと 2 になるはずです。その自然数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {ho} with ⟨k, hk⟩`"
  rcases ho with ⟨k, hk⟩
  Hint (strict := true) "等式から 1 を引くと、自然数の二倍が 1 になります。これは不可能です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTactic «have» exact
NewTheorem Nat.prime_two
NewDefinition Odd Nat.Prime

Conclusion "
### 証明を振り返る
すべての素数が奇数だと仮定すると、素数2も奇数になるはずです。しかし2は偶数であり奇数ではありません。よって元の全称命題は偽です。
`h 2 hp` は、全称命題の対象を2に指定して、含意の仮定である素数性の証明を渡す操作です。`have` は得た証明に名前を付けます。
"
