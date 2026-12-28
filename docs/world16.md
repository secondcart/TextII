# 第16回　写像の合成と商集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全34問。`g ∘ f` が全単射なら f と g もそれぞれ全単射でしょうか。中間の集合で何が起こるかを調べたあと、同値な入力をまとめて商集合の上に写像を定めます。

第10・26・34問には紙の課題があります。解答例と Lean の模範解答は別々に開けます。[補助教材](../Test/World16Supplement.lean) では、中間集合についての同値、合同類の対応を作れる条件、整数の平方写像の同値類を確認できます。

## 第1問　合成写像の値の復習

第13回の合成を思い出しましょう。`f : α → β` と `g : β → γ` に対し、`(g ∘ f) a` を計算するとき、先に使う写像と途中の値の型は何でしょうか。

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

二つの単射を続けて使います。合成の出力が等しいとき、どちらの単射性を先に使えば、中間の値が等しいと分かるでしょうか。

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

第2問では等号を入力へさかのぼりました。今度は終点 c を決めて、そこに届く出発点を探します。中間の元はどちらの全射性から得られますか。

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

第14回で全単射の証明を二つの部分に分けました。第2・3問のどちらに、仮定のどの部分を渡せばよいでしょうか。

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

ここからは合成の性質が分かっている場合です。もし f が二つの入力を同じ値に送ったら、続く g はその入力を区別できるでしょうか。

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

第5問の単射性を全射性に替えます。合成が c に届くとき、どの中間の値を g に渡せば c に届くでしょうか。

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

第5・6問を一緒に使います。合成が全単射だと分かれば、最初と最後の写像についてそれぞれ何を結論できますか。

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

第7問からさらに、二つの写像がそれぞれ全単射だと言えるでしょうか。第14回の `TextII.oneToTwo` と `TextII.twoToOne` を使って、まず `Unit → Bool` と `Bool → Unit` を続けた合成を調べます。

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

第8問の合成の途中で、`Bool` の元はすべて使われたでしょうか。`TextII.oneToTwo` の入力を動かしても届かない値を探しましょう。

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

第9問で使われなかった中間の元にも、後の写像は定義されています。`TextII.twoToOne` が区別できない二つの入力を見つけられますか。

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

### 紙で考える課題


一元集合 {1} から {a, b} への写像 f と、そこから {1} への写像 g を矢印で描きましょう。合成は全単射なのに、f と g はそれぞれどの性質を満たさないでしょうか。一般に合成が全単射のとき、「f が全射」と「g が単射」が同値になることも示してください。

<details>
<summary>紙の課題の解答例を開く</summary>

例えば `f(1) = a`、`g(a) = g(b) = 1` とします。

![左の 1 から中間の a へ、中間の a と b から右の 1 へ矢印が伸びる。b には左から矢印が来ない。](world16-composition.svg)

合成は {1} の恒等写像なので全単射です。f の像には b がなく、f は全射ではありません。g では a と b の値が一致し、g は単射ではありません。b を通る入力がないため、この重なりは合成には現れません。

**一般の場合**　`f : A → B`、`g : B → C` とし、合成が全単射だとします。第5・6問から f は単射、g は全射です。さらに次の二つの向きが示せます。

- f が全射だとします。`g(b) = g(b′)` のとき、`f(a) = b`、`f(a′) = b′` となる入力を取れます。合成の単射性から `a = a′`、したがって `b = b′` となり、g は単射です。
- g が単射だとします。任意の `b ∈ B` に対し、合成の全射性から `g(f(a)) = g(b)` となる a があります。g の単射性から `f(a) = b` なので f は全射です。

したがって、この仮定のもとでは残りの二つの性質は同値です。どちらか一方が加われば、f も g も全単射になります。

</details>

## 第11問　自然な射影

第11回の商型に戻ります。`s : Setoid α` による同値関係を `s.r a b` と書きます。仮定やゴールでは、同じ関係が `s a b` と表示されます。元 a をその類に送る射影 `TextII.projection s` を、商型の構成子でどう書けますか。画面の `⟦a⟧` は `Quotient.mk s a` を表します。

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

第11問の射影で届かない類はあるでしょうか。`Quotient.inductionOn` を使うと、任意の類 q についての命題を、任意の a から作った類 `⟦a⟧` についての命題に帰着できます。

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

代表元 a の値 `f a` を、その類の値にしたいとします。別の代表元 b で計算してもよいのはなぜでしょうか。`Quotient.lift` は `f` と、その条件の証明 `h` から商型上の写像を作ります。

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

## 第14問　代表元を替えて値を計算する

第13問の `Quotient.lift (s := s) f h` に `TextII.descend s f h` と名前を付けます。入力には a の類を渡し、出力は同じ類の別の代表元 b で計算します。計算規則のあと、どの仮定が必要でしょうか。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a b : α) (hab : s.r a b) : TextII.descend s f h (TextII.projection s a) = f b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
射影した a の類での値は、計算規則により `f a` です。ここから `f b` に移るには、代表元が同値であることと、同値な入力で値が一致するという仮定の両方が必要です。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a b : α) (hab : s.r a b) : TextII.descend s f h (TextII.projection s a) = f b := by
  rw [TextII.descendOnRep]
  exact h a b hab
```

</details>

## 第15問　商集合を通る写像の存在

第14問までの点ごとの計算を、写像の等号で表しましょう。元を類に送り、次にその類の値を求めると、元の f を再現できるでしょうか。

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

別の写像 H も `f = H ∘ TextII.projection s` を満たすとします。二つの写像を任意の類 q で比べるには、第12問をどう使えますか。写像の等号を入力 a で読むときは第13回の `congrFun` が使えます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の商型の元はある a の同値類です。条件を満たす写像は、この元で必ず f(a) という値を取ります。`congrFun hH a` は写像の等号を a での等号に変えます。したがって二つの候補はどの元でも同じ値を取り、一致します。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  funext q
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  rw [← ha]
  have hv : f a = H (TextII.projection s a) := congrFun hH a
  exact hv.symm
```

</details>

## 第17問　写像の一意存在

第15問で候補が条件を満たし、第16問で他の候補もそれに一致すると分かりました。`∃!` の証明には、この二つの証明と何を渡せばよいでしょうか。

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

元の f が全射なら、商の上に降ろした写像の出力に欠けは生じるでしょうか。第15問の合成で、全射性を調べたい写像がどちら側にあるかに注目してください。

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

ここからは整数の合同類で試します。`TextII.Mod d` は法 d の商型、`TextII.qmod d` はその射影です。整数 n の行き先を第11問の構成子で表せますか。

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

法 4 の同じ類から二つの代表元を取ります。この二つは法 2 でも同じ類に入るでしょうか。第11回の `TextII.modRel` は、差が法の整数倍であることを表します。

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

第20問で得たのは整数どうしの合同です。法 2 の類を返す写像を降ろすために、この合同をどんな等号に直せばよいでしょうか。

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

第21問の証明で `TextII.qmod 2` を法 4 の商の上に降ろした写像が `TextII.mod4To2` です。n の類を渡すと、どの類が返りますか。

```lean
example (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
法 4 で n の類を取り、商型上の写像に入れます。定義に従えば返ってくるのは n の法 2 での類です。第21問の `TextII.mod4To2Respect` が、代表元を替えても結果が変わらないことを保証します。

### Lean での証明

```lean
example (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  rfl
```

</details>

## 第23問　法4から法2への写像は全射

法 2 のどの類にも、第22問の写像で届くでしょうか。第18問を使うには、整数からどの商型への射影が全射だと分かればよいですか。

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

## 第24問　法4で0と4は同値

行き先を法 3 に替える前に、入力の側で 0 と 4 を比べます。法 4 で同じ類を表すことを、差の定義から示してください。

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

## 第25問　法3で0と4は異なる

第24問で比べた二つの整数を法 3 で見ます。類が等しいと仮定すると、どんな整数の等式を満たす必要があるでしょうか。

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

法 4 の類から法 3 の類への写像はたくさんあります。例えば決まった一つの類をいつも返せます。では、すべての整数 n について「n の類を n の類に送る」という指定を守れるでしょうか。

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

### 紙で考える課題


正の整数 m, n に対し、すべての整数 a について、法 m の a の類を法 n の a の類に送る写像が存在するための必要十分条件を求めましょう。必要性と十分性を分けて説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

必要十分条件は **n が m を割り切ること**、すなわち `n ∣ m` です。整数 a の法 m の類を [a]ₘ と書きます。

**必要性**　[m]ₘ と [0]ₘ は同じ入力です。指定どおりの写像があれば、出力 [m]ₙ と [0]ₙ も一致します。したがって差 m − 0 は n の倍数です。

**十分性**　m = nd と書きます。[a]ₘ = [b]ₘ なら、ある整数 k があって a − b = mk = n(dk) です。よって [a]ₙ = [b]ₙ となり、[a]ₘ に [a]ₙ を対応させても、代表元の選び方で値が変わりません。

2 は 4 を割り切るので法 4 から法 2 へはこの規則が使えます。3 は 4 を割り切らないので法 4 から法 3 へは使えません。どの入力にも [0]₃ を返す定値写像は作れます。

</details>

## 第27問　商写像の単射性の特徴付け

一般の同値関係に戻ります。第12問で射影は常に全射だと分かりました。さらに単射であるためには、同じ類に入る二つの元の間にどんな条件が必要でしょうか。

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

## 第28問　同じ値を取る入力の同値関係

今度は写像 f から同値関係を作ります。`TextII.fiberSetoid f` では、入力 a と b が同じ類に入るかどうかを、どの二つの値で判定しますか。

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

## 第29問　終域を像に変更する

第28問で入力をまとめました。出力の側も、実際に届いた値の集合 `Set.range f` に絞ります。`TextII.toRange f a` の値と、像に属することの証明を区別しましょう。

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の a について `f a` が像に属する証人は a 自身です。したがって値を変えずに終域を像へ狭められます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  rfl
```

</details>

## 第30問　像への写像は代表元によらない

同じ類の二元を第29問の写像で送ります。像への所属を示した証明が違っても、部分型の元として等しいと示すにはどこを比べればよいでしょうか。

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

## 第31問　商型から像への写像の値

第30問で `TextII.toRange f` を商の上に降ろせると分かりました。その写像 `TextII.quotientToRange f` に a の類を渡して、第13問の計算規則を確かめましょう。

```lean
example {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a の同値類を像へ送ると、その値は `f a` です。この計算式を使うと、商上の単射性と全射性を元の写像の言葉で調べられます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  rfl
```

</details>

## 第32問　商型から像への写像は単射

第31問の写像が二つの類を同じ値に送ったとします。各類を代表元で書き直すと、第28問の同値関係について何が言えるでしょうか。

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力が等しい二つの類から代表元を取ると、代表元は定義により同値です。`congrArg Subtype.val hqr` で取り出した出力の等号を `Quotient.sound` に渡すと、類そのものが一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  intro q r hqr
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  rw [← ha, ← hb] at hqr
  rw [← ha, ← hb]
  have heq : f a = f b := congrArg Subtype.val hqr
  exact Quotient.sound heq
```

</details>

## 第33問　商型から像への写像は全射

第32問で異なる類は区別できました。今度は像のどの元にも届くかを確かめます。`y : Set.range f` のもつ `y.property` から、どんな入力を取り出せますか。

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

元の f に単射性も全射性も仮定していません。入力を同じ出力ごとにまとめ、終域を像に絞ると、なぜ両方の性質がそろうのでしょうか。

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

### 第16回のまとめ

#### 合成から分かること
`g ∘ f` が単射なら f は単射、全射なら g は全射です。一方、合成が全単射でも f が使わない中間の元があると、f の全射性や g の単射性は保証されません。第8〜10問では `Unit` から `Bool` を経て `Unit` に戻る例で確かめました。

#### 商を通る写像
同値な a と b に対して `f a = f b` なら、a の類を `f a` に送る写像 F が定まります。これが `f = F ∘ TextII.projection s` の意味です。すべての類が射影で得られるので、F の値はどこでも決まり、候補は一つです。

#### 代表元を替えてもよいか
法 4 で合同な二つの整数は法 2 でも合同です。したがって代表元をそのまま使って法 2 の類に送れます。法 3 では 0 と 4 が別々の類に入るため、同じ指定では一つの入力に二つの出力が必要になってしまいます。

#### 商集合と像の全単射
`f a = f b` で入力をまとめると、同じ値を与える入力はすでに同じ類です。像のどの元にも、その値を与える入力があります。この二つの事実から、a の類を `f a` に送る写像が商集合と像の間の全単射になります。

#### 代表元と選択公理
第14回では全射から右逆写像を作るため、すべての出力に対して入力を一つずつ選びました。今回は `Quotient.inductionOn` で任意の代表元について証明し、`Quotient.lift` で値が代表元によらないことを使いました。各類の代表元を一斉に選ぶ必要はありません。商を通る写像の一意存在と、商集合と像の全単射の証明には、排中律も選択公理も使いません。

一方、整数の合同類の例では、第11回の `TextII.modSetoid` を使います。その証明まで Lean でたどると `Classical.choice` への依存があります。これは、今回の写像を作るために代表元の選択が必要だという意味ではありません。

次に学べるのは第17回「有限集合と無限集合」です。

</details>

### 紙で考える課題


整数の平方写像 `f : ℤ → ℤ`、`f n = n ^ 2` を考えます。`TextII.fiberSetoid f` による 0, 1, 2, 3 の同値類と、その行き先を表にしましょう。一般の類の形と、像の各元にちょうど一つの類が対応する理由も説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

整数 a の同値類を [a] と書きます。`b ∈ [a]` の条件は `b² = a²` です。

| 代表元 a | 同値類 [a] | 対応する像の元 |
| --- | --- | --- |
| 0 | {0} | 0 |
| 1 | {−1, 1} | 1 |
| 2 | {−2, 2} | 4 |
| 3 | {−3, 3} | 9 |

`b² = a²` は `(b − a)(b + a) = 0` と同値です。整数の積が 0 になるのはどちらかの因数が 0 のときなので、`[a] = {a, −a}` です。a = 0 のときだけ二つの候補が重なります。

像は平方数全体 {0, 1, 4, 9, …} です。例えば 2 には届きません。像にある値はどれもある整数 a の平方なので、[a] から届きます。同じ平方を与える二つの代表元は初めから同じ類に入ります。したがって、各平方数に対応する類はちょうど一つです。

</details>
