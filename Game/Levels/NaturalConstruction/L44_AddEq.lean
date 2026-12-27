import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 44
Title "再帰で定めた加法は通常の加法と一致する"

Introduction "
第42問の基底と第43問の帰納段階をつなぎます。`n` と `k` のどちらについて帰納すれば、再帰規則と同じ向きに進めますか。

第24問では、集合 ω の元に対する帰納法を最小性から導きました。ここで扱うのは Lean の `ℕ` なので、第17回第16問で使った `TextII.natInduction` を適用します。
"

/-- 再帰で定めた加法は通常の加法と一致する。 -/
Statement (n k : ℕ) : TextII.addRec n k = n + k := by
  Hint "第二引数 `{k}` を `revert` でゴールに戻して全称命題にします。"
  Hint (hidden := true) "入力例　`revert {k}`"
  revert k
  Hint "`TextII.natInduction` を使い、0 の場合と後者に進む場合に分けます。"
  Hint (hidden := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint "第一引数は固定したまま、第42問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.addRecEqZero {n}`"
  exact TextII.addRecEqZero n
  Hint "第43問に第一引数だけを渡すと、任意の第二引数で働く帰納段階が得られます。"
  Hint (hidden := true) "入力例　`exact TextII.addRecEqStep {n}`"
  exact TextII.addRecEqStep n

NewTheorem TextII.addRecEq
DisabledTheorem TextII.addRecEq

Conclusion "
### 紙の証明
第一引数 `n` を固定して、第二引数 `k` について帰納します。`k = 0` のときは第42問で両辺が `n` になります。`k` での一致を仮定すると、第43問によりその後者でも一致します。したがって、すべての自然数 `n, k` について `TextII.addRec n k = n + k` が成り立ちます。

### 紙で考える課題
第39・40問の規則だけで `TextII.addRec 3 2` を計算しましょう。次に、通常の加法との一致を使わずに `TextII.addRec 0 k = k` を `k` についての帰納法で証明してください。第一引数の 0 と第二引数の 0 は、どこで役割が違いますか。
"
