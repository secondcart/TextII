import Game.Topics.Propositions

World "Propositions"
Level 4
Title "反例：「すべての素数は奇数である」を否定する"

Introduction "
素数は 1 より大きく、正の約数が 1 と自分自身だけの自然数です。`Nat.Prime n` は「`n` は素数である」、`Odd n` は「`n` は奇数である」という命題です。

「すべての素数は奇数である」を否定するには、反例が一つあれば十分です。どの自然数を選びますか。

途中で分かったことに名前を付けるには `have` を使います。例えば、`p` が命題 `P` の証明なら、`have hp : P := p` と書くと、以後その証明を `hp` という名前で使えます。
"

/-- 反例：「すべての素数は奇数である」を否定する。 -/
Statement : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  Hint "偶数の素数はありますか？　まず「すべての素数は奇数である」と仮定して、矛盾を目指しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "小さい自然数から順に調べてみましょう。偶数の素数を見つけたら、それが素数であることの証明に名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : Nat.Prime 2 := Nat.prime_two`"
  have hp : Nat.Prime 2 := Nat.prime_two
  Hint (strict := true) "選んだ数と、その数が素数であることの証明を仮定に渡しましょう。その数は奇数でもあるはずです。"
  Hint (hidden := true) (strict := true) "入力例　`have ho : Odd (2 : ℕ) := {h} 2 {hp}`"
  have ho : Odd (2 : ℕ) := h 2 hp
  Hint "奇数は、ある自然数を二倍して 1 を足した数です。その自然数と、条件を表す等式を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {ho} with ⟨k, hk⟩`"
  rcases ho with ⟨k, hk⟩
  Hint "等式から 1 を引くと、自然数の二倍が 1 になります。これは不可能です。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTactic «have» exact
NewTheorem Nat.prime_two
NewDefinition Odd Nat.Prime

Conclusion "
### 証明を振り返る
すべての素数が奇数だと仮定します。2 は素数なので、仮定によれば 2 は奇数です。するとある自然数 `k` について `2 = 2 * k + 1` となり、`2 * k = 1` です。自然数の二倍が 1 になることはないので矛盾です。

最初の `have` で、2 が素数だという定理 `Nat.prime_two` に `hp` と名前を付けました。次の `have` では、仮定 `h` に数とその素数性の証明を順に渡し、`h 2 hp` で得た「2 は奇数である」の証明に `ho` と名前を付けました。
"
