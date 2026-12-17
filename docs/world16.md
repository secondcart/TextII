# 第16回　写像の合成と商集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全34問。合成の性質を確かめ、代表元によらない写像を商上に作ることが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World16Supplement.lean)

## 第1問　合成写像の値の復習

f は α から β へ、g は β から γ へ写します。合成の式では、a に近い方の関数が先に働きます。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
合成写像の定義では、入力 a に対して f の出力を g の入力に使います。したがって、どの a でも (g ∘ f) a = g (f a) が成り立ちます。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  rfl
```

</details>

## 第2問　単射同士の合成

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

出力の等号から g の単射性、次に f の単射性を利用します。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
g(f(a)) = g(f(b)) とします。g の単射性を使うと f(a) = f(b) です。次に f の単射性を使えば a = b を得ます。外側から順に入力を復元しました。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro a b hab
  have hmid : f a = f b := hg hab
  apply hf
  exact hmid
```

</details>

## 第3問　全射同士の合成

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

終域から逆向きに証人を探します。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の出力 c に対し、g の全射性から g(b) = c となる b を取ります。f の全射性から f(a) = b となる a を取れば、合成は a を c に送ります。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  intro c
  rcases hg c with ⟨b, hb⟩
  rcases hf b with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  change g (f a) = c
  rw [ha]
  exact hb
```

</details>

## 第4問　全単射同士の合成

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

既に証明した二つの命題を組み合わせます。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一つ目と二つ目の写像がともに単射なら合成も入力を区別できます。ともに全射なら原像を逆順にたどれるので、合成は全単射です。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  constructor
  exact TextII.compInjective f g hf.1 hg.1
  exact TextII.compSurjective f g hf.2 hg.2
```

</details>

## 第5問　合成が単射なら最初が単射

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

最初の写像で区別を失うと、合成で区別を取り戻せません。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
f(a) = f(b) なら g を両辺に作用させて g(f(a)) = g(f(b)) です。仮定した合成の単射性を適用して a = b を得ます。g 自身の単射性は必要ありません。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  apply h
  exact hcomp
```

</details>

## 第6問　合成が全射なら最後が全射

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

合成が到達する値は最後の写像も到達する値です。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の c を取ると、合成が全射なので g(f(a)) = c となる a が存在します。そこで f(a) を g の入力に選びます。これが求める c の原像です。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro c
  rcases h c with ⟨a, ha⟩
  refine ⟨f a, ?_⟩
  exact ha
```

</details>

## 第7問　合成が全単射の場合

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

合成の単射性から f の単射性、全射性から g の全射性を得ます。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
合成の単射性から最初の写像の単射性が、合成の全射性から最後の写像の全射性がそれぞれ従います。全単射の仮定をこの二つの性質に分けて適用します。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  constructor
  exact TextII.injectiveOfComp f g h.1
  exact TextII.surjectiveOfComp f g h.2
```

</details>

## 第8問　中間集合の反例：合成は全単射

第14回の `oneToTwo` と `twoToOne` を再利用します。`Unit` は一元型です。

```lean
example : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一元の型から二元の型を経て元に戻る合成は恒等写像です。途中の型の大きさが違っていても、合成だけを見れば全単射になります。

### Lean での証明

```lean
example : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  constructor
  intro a b hab
  cases a
  cases b
  rfl
  intro c
  cases c
  exact ⟨(), rfl⟩
```

</details>

## 第9問　中間集合の反例：最初は非全射

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

`oneToTwo` は常に `false` を返すため `true` に到達しません。

```lean
example : ¬ Function.Surjective TextII.oneToTwo := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一つ目の写像が使う中間の値は `false` だけです。`true` には原像がないので、合成が全射でも一つ目は全射とは限りません。

### Lean での証明

```lean
example : ¬ Function.Surjective TextII.oneToTwo := by
  intro h
  rcases h true with ⟨a, ha⟩
  cases ha
```

</details>

## 第10問　中間集合の反例：最後は非単射

合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

`twoToOne` は `false` と `true` をともに () に送ります。

```lean
example : ¬ Function.Injective TextII.twoToOne := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つ目の写像は `false` と `true` を同じ値に送ります。合成の途中では一方しか使わないため、この衝突は合成の単射性を妨げません。

### Lean での証明

```lean
example : ¬ Function.Injective TextII.twoToOne := by
  intro h
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  have hbad : false = true := h heq
  cases hbad
```

</details>

## 第11問　自然な射影

第11回の `Setoid` と `Quotient` を復習します。商写像は各元をその同値類へ送ります。

```lean
example {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
射影の定義は、代表元 a にその同値類を対応させることです。商型の構成子に a を渡したものと一致します。この段階で代表元を一意に選ぶ必要はありません。

### Lean での証明

```lean
example {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  rfl
```

</details>

## 第12問　商写像は常に全射

`Quotient.inductionOn` は商型の元についての命題を、すべての代表元についての命題に帰着します。自然数の帰納法ではありません。

```lean
example {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商集合の各元は何らかの代表元の同値類です。その代表元が商写像による原像になるため、商写像は常に全射です。

### Lean での証明

```lean
example {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a, rfl⟩
```

</details>

## 第13問　Quotient.lift の計算規則

元の写像 f と同値な代表元で値が一致する証明 h を渡すことで、商型からの写像が定義できます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同値な入力で値が一致することを示せば、商の上に写像を定められます。代表元から作った類での値は、元の写像をその代表元に適用した値です。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  rfl
```

</details>

## 第14問　商型からの写像：代表元での値

商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

`descend` は `Quotient.lift` を用いた学習用の定義です。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商集合上で値を求める際は、代表元に戻して元の写像で計算できます。代表元の選び方に依存しないことがこの計算を正当化します。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl
```

</details>

## 第15問　商集合を通る写像の存在

可換図式 `f = F ∘ projection s` を、具体的な候補 `F = descend s f h` について確認します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
同値な代表元で f の値が一致するので、類に対してその代表元の f の値を返す写像を定められます。射影の後でこの写像を使えば、任意の a で f(a) が復元されます。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  funext a
  rfl
```

</details>

## 第16問　商集合を通る写像の一意性

商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

別の候補 H が同じ合成を満たすと仮定します。商写像の全射性がすべての値を決めます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の商型の元はある a の同値類です。条件を満たす写像は、この元で必ず f(a) という値を取ります。したがって二つの候補はどの元でも同じ値を取り、一致します。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  funext q
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  rw [← ha]
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  exact hv.symm
```

</details>

## 第17問　写像の一意存在

商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

候補、その条件、一意性の三つを与えます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
同値な入力で値が一致することから商型上に写像を作れます。また各同値類は代表元で表せるため、その値は元の写像で決まり一意です。存在と一意性を組み合わせます。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  exact TextII.factorExist s f h
  intro H hH
  exact TextII.factorUniqueness s f h H hH
```

</details>

## 第18問　商集合を通る写像の全射性

商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

元の写像が全射なら、合成の最後にある `descend` も全射です。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
元の写像で y の原像を一つ選ぶと、その同値類が商集合上の写像で y の原像になります。商を通しても全射性は保たれます。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  exact hf
```

</details>

## 第19問　合同類への商写像

法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

第11回の `modSetoid` を再利用して、法 d の商型 `Mod d` を定義します。

```lean
example (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
法 d の商写像は、整数 n を n が代表する合同類に送ります。同じ類を異なる整数で表せることが、剰余の代表を一つ選ぶ操作との違いです。

### Lean での証明

```lean
example (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  rfl
```

</details>

## 第20問　法4の合同なら法2の合同

法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

差が 4k なら 2(2k) と書けます。

```lean
example (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a−b が 4k なら a−b = 2(2k) と書けます。2k は整数なので、法 4 で合同な代表元は必ず法 2 でも合同になります。

### Lean での証明

```lean
example (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  rcases h with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨2 * k, ?_⟩
  rw [hk]
  ring
```

</details>

## 第21問　法2の商型の等号

法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

法4で同値な代表元の出力は法2で等しくなります。

```lean
example (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
法 4 の合同から法 2 の合同を導けます。後者は、二つの代表元の法 2 での同値類が一致することを意味します。よって代表元の選び方は値に影響しません。

### Lean での証明

```lean
example (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  apply Quotient.sound
  exact TextII.mod4To2Rel a b h
```

</details>

## 第22問　法4から法2への写像

法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

代表元によらない証明を使って定義した `mod4To2` の値を確認します。

```lean
example (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
法 4 で n の類を取り、商型上の写像に入れます。定義に従えば返ってくるのは n の法 2 での類です。前問の結果が代表元の選び方によらないことを保証します。

### Lean での証明

```lean
example (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  rfl
```

</details>

## 第23問　法4から法2への写像は全射

整数から法2の商型への商写像は全射です。この事実を `descendSurjective` に渡します。

```lean
example : Function.Surjective TextII.mod4To2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
法 2 の任意の類に対し、代表元をそのまま使って法 4 の類を作れます。これを写すと指定された法 2 の類に戻ります。

### Lean での証明

```lean
example : Function.Surjective TextII.mod4To2 := by
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  exact TextII.projectionSurjective (TextII.modSetoid 2)
```

</details>

## 第24問　反例の準備：法4で0と4は同値

法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

法4では 0 - 4 = 4 × (-1) です。

```lean
example : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 と 4 の差は 4 の倍数です。法 4 の類を入力とする写像は、この二つを同じ入力として扱う必要があります。

### Lean での証明

```lean
example : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  apply Quotient.sound
  refine ⟨-1, ?_⟩
  norm_num
```

</details>

## 第25問　反例の準備：法3で0と4は異なる

法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

法3では 0 - 4 が3の倍数ではありません。

```lean
example : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 と 4 の差は 3 の倍数ではありません。法 4 で同じ入力を法 3 では異なる出力に送るため、代表元をそのまま使う規則は破綻します。

### Lean での証明

```lean
example : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  intro heq
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  rcases hr with ⟨k, hk⟩
  omega
```

</details>

## 第26問　指定された法4から法3への写像は存在しない

法4から法3への写像すべてが存在しないのではなく、同じ整数の代表元を対応させる指定の式が不可能です。

```lean
example : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 と 4 は法 4 では同じ類を表します。写像なら同じ入力を同じ出力に送らなければなりません。しかし法 3 では 0 と 4 の類は違うので、指定した写像は作れません。

### Lean での証明

```lean
example : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  intro h
  rcases h with ⟨F, hF⟩
  apply TextII.q3ZeroNeFour
  have heq := congrArg F TextII.q4ZeroEqFour
  rw [hF 0, hF 4] at heq
  exact heq
```

</details>

## 第27問　商写像の単射性の特徴付け

法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

同値な元を区別できることと、同値な元が必ず等しいことは同値です。

```lean
example {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
射影が単射なら、同値な二元は射影の値が等しいので自分自身も等しくなります。逆に同値な二元が常に等しいなら、射影の値の一致から同値性を取り出して元の一致が従います。

### Lean での証明

```lean
example {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  constructor
  intro hi a b hab
  apply hi
  exact Quotient.sound hab
  intro h a b hab
  apply h a b
  exact Quotient.exact hab
```

</details>

## 第28問　補充：同じ値を取る入力の同値関係

写像 f に対して同じ値を取ることを同値関係にします。`fiberSetoid` の `iseqv` は等号の三つの性質で証明されています。

```lean
example {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
f の値が等しいという関係は、出力の等号から反射性・対称性・推移性を受け継ぎます。一つの類には同じ出力の入力がすべて集まります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  rfl
```

</details>

## 第29問　補充：終域を像に変更する

同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

`Set.range f` を型として使うと、値と像への所属証明を持つ部分型になります。

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の x について f x が像に属する証人は x 自身です。したがって値を変えずに終域を像へ狭められます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  rfl
```

</details>

## 第30問　補充：像への写像は代表元によらない

同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

同じ出力を取る二元から、部分型の元としての等号を証明します。

```lean
example {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同値な二元の出力は定義により等しくなります。像への所属の証明が違っても、値が一致すれば像の元として同じです。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  apply Subtype.ext
  exact h
```

</details>

## 第31問　補充：商型から像への写像の値

同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

先ほどの代表元によらない証明を使って `quotientToRange` を定義しました。

```lean
example {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x の同値類を像へ送ると、その値は f x です。この計算式を使うと、商上の単射性と全射性を元の写像の言葉で調べられます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  rfl
```

</details>

## 第32問　補充：商型から像への写像は単射

商写像の全射性で二つの商型の元を代表元で表し、同じ値を取れば同値であるという定義に戻ります。

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力が等しい二つの類から代表元を取ると、代表元は定義により同値です。したがって二つの類そのものが一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  intro q r hqr
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  rw [← ha, ← hb] at hqr
  rw [← ha, ← hb]
  have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr
  exact Quotient.sound heq
```

</details>

## 第33問　補充：商型から像への写像は全射

同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

像の任意の元には、その値を与える入力が存在します。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像の元はある f x と書けます。入力 x の同値類を取ればその元に写るので、像のすべての元が実現されます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  apply Subtype.ext
  exact ha
```

</details>

## 第34問　総仕上げ：商集合と像の間の全単射

同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

同値関係・商型・写像・像・単射と全射を組み合わせる補充演習です。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ出力を取る入力を一つの類にまとめると、一つの出力にちょうど一つの類が対応します。これで商集合と像の全単射が得られました。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.quotientToRangeInjective f
  exact TextII.quotientToRangeSurjective f
```

</details>
