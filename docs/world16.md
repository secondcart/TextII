# 第16ワールド：合成と単射・全射

Math215 第II巻 第16章（193〜196ページ）、第29回講座。

## 1. 合成写像の値の復習

合成は最初に f、次に g を適用します。型の対応にも注意しましょう。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  rfl
```

合成の記号と適用順序を確認しました。

## 2. 命題16.1(1)：単射同士の合成

出力の等号から g の単射性、次に f の単射性を利用します。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro a b hab
  change g (f a) = g (f b) at hab
  have hmid : f a = f b := hg hab
  apply hf
  exact hmid
```

単射性を利用する順序は写像の適用順序と逆です。

## 3. 命題16.1(2)：全射同士の合成

終域から逆向きに証人を探します。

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

二つの全射性から必要な入力を構成できました。

## 4. 全単射同士の合成

既に証明した二つの命題を組み合わせます。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  constructor
  exact TextII.compInjective f g hf.1 hg.1
  exact TextII.compSurjective f g hf.2 hg.2
```

証明済みの定理の再利用です。

## 5. 命題16.1(3)：合成が単射なら最初が単射

最初の写像で区別を失うと、合成で区別を取り戻せません。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  apply h
  exact hcomp
```

g の単射性は仮定していません。

## 6. 命題16.1(4)：合成が全射なら最後が全射

合成が到達する値は最後の写像も到達する値です。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro c
  rcases h c with ⟨a, ha⟩
  refine ⟨f a, ?_⟩
  exact ha
```

証人の型が β であることに注意しましょう。

## 7. 演習16.2：合成が全単射の場合

合成の単射性から f の単射性、全射性から g の全射性を得ます。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  constructor
  exact TextII.injectiveOfComp f g h.1
  exact TextII.surjectiveOfComp f g h.2
```

f の全射性と g の単射性までは保証されません。

## 8. 中間集合の反例：合成は全単射

第14回の oneToTwo と twoToOne を再利用します。Unit は一元型です。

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

中間集合 Bool の true は合成では使われません。

## 9. 中間集合の反例：最初は非全射

oneToTwo は常に false を返すため true に到達しません。

```lean
example : ¬ Function.Surjective TextII.oneToTwo := by
  intro h
  rcases h true with ⟨a, ha⟩
  change false = true at ha
  cases ha
```

合成が全単射でも最初は全射とは限りません。

## 10. 中間集合の反例：最後は非単射

twoToOne は false と true をともに () に送ります。

```lean
example : ¬ Function.Injective TextII.twoToOne := by
  intro h
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  have hbad : false = true := h heq
  cases hbad
```

合成が全単射でも最後は単射とは限りません。

## 11. 定義16.3：自然な射影

第11回の Setoid と Quotient を復習します。商写像は各元をその同値類へ送ります。

```lean
example {α : Type*} (s : Setoid α) (a : α) : TextII.projection s a = Quotient.mk s a := by
  rfl
```

商型を教科書の商集合に対応させます。

## 12. 商写像は常に全射

Quotient.inductionOn は商型の元についての命題を、すべての代表元についての命題に帰着します。自然数の帰納法ではありません。

```lean
example {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a, rfl⟩
```

任意の商型の元には代表元が存在します。

## 13. Quotient.lift の計算規則

元の写像 f と同値な代表元で値が一致する証明 h を渡すことで、商型からの写像が定義できます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : Quotient.lift (s := s) f h (Quotient.mk s a) = f a := by
  rfl
```

代表元によらない証明 h が定義に必要です。

## 14. 商型からの写像：代表元での値

descend は Quotient.lift を用いた学習用の定義です。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl
```

商型上の写像の値は元の写像の値と一致します。

## 15. 命題16.4：商集合を通る写像の存在

可換図式 f = F ∘ projection s を、具体的な候補 F = descend s f h について確認します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  funext a
  rfl
```

元の写像を商写像との合成で表せました。

## 16. 命題16.4：商集合を通る写像の一意性

別の候補 H が同じ合成を満たすと仮定します。商写像の全射性がすべての値を決めます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  funext q
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  rw [← ha]
  change H (TextII.projection s a) = f a
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  exact hv.symm
```

商写像の全射性によって候補の値はすべて決まります。

## 17. 命題16.4：写像の一意存在

候補、その条件、一意性の三つを与えます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  exact TextII.factorExist s f h
  intro H hH
  exact TextII.factorUniqueness s f h H hH
```

命題16.4の存在と一意性を完成させました。

## 18. 商集合を通る写像の全射性

元の写像が全射なら、合成の最後にある descend も全射です。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  exact hf
```

合成の定理と商写像が結び付きました。

## 19. 合同類への商写像

第11回の modSetoid を再利用して、法 d の商型 Mod d を定義します。

```lean
example (d n : ℤ) : TextII.qmod d n = Quotient.mk (TextII.modSetoid d) n := by
  rfl
```

法を変えて同じ構成を使えます。

## 20. 例16.5：法4の合同なら法2の合同

差が 4k なら 2(2k) と書けます。

```lean
example (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  rcases h with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨2 * k, ?_⟩
  rw [hk]
  ring
```

代表元によらないことの根拠です。

## 21. 例16.5：法2の商型の等号

法4で同値な代表元の出力は法2で等しくなります。

```lean
example (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  apply Quotient.sound
  change TextII.modRel 2 a b
  exact TextII.mod4To2Rel a b h
```

指定された対応が代表元によらないことを証明しました。

## 22. 例16.5：法4から法2への写像

代表元によらない証明を使って定義した mod4To2 の値を確認します。

```lean
example (n : ℤ) : TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n := by
  rfl
```

指定された対応が正しい写像として定義できました。

## 23. 法4から法2への写像は全射

整数から法2の商型への商写像は全射です。この事実を descendSurjective に渡します。

```lean
example : Function.Surjective TextII.mod4To2 := by
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  exact TextII.projectionSurjective (TextII.modSetoid 2)
```

一般定理を合同類の具体例に適用しました。

## 24. 反例の準備：法4で0と4は同値

法4では 0 - 4 = 4 × (-1) です。

```lean
example : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  apply Quotient.sound
  change TextII.modRel 4 0 4
  refine ⟨-1, ?_⟩
  norm_num
```

0 と 4 は法4の同じ商型の元です。

## 25. 反例の準備：法3で0と4は異なる

法3では 0 - 4 が3の倍数ではありません。

```lean
example : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  intro heq
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  rcases hr with ⟨k, hk⟩
  omega
```

法4と法3では代表元の同一視が異なります。

## 26. 例16.5：指定された法4から法3への写像は存在しない

法4から法3への写像すべてが存在しないのではなく、同じ整数の代表元を対応させる指定の式が不可能です。

```lean
example : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  intro h
  rcases h with ⟨F, hF⟩
  apply TextII.q3ZeroNeFour
  have heq := congrArg F TextII.q4ZeroEqFour
  rw [hF 0, hF 4] at heq
  exact heq
```

式が well-defined でないことを存在の否定として証明しました。

## 27. 演習16.6：商写像の単射性の特徴付け

同値な元を区別できることと、同値な元が必ず等しいことは同値です。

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

商写像は常に全射なので、この条件は全単射性も特徴付けます。

## 28. 補充：同じ値を取る入力の同値関係

写像 f に対して同じ値を取ることを同値関係にします。fiberSetoid の iseqv は等号の三つの性質で証明されています。

```lean
example {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  rfl
```

同じ出力に向かう入力を一つにまとめます。

## 29. 補充：終域を像に変更する

Set.range f を型として使うと、値と像への所属証明を持つ部分型になります。

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.toRange f a).val = f a := by
  rfl
```

像を集合としてだけでなく型としても扱えます。

## 30. 補充：像への写像は代表元によらない

同じ出力を取る二元から、部分型の元としての等号を証明します。

```lean
example {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  apply Subtype.ext
  exact h
```

商型から像への写像を定義する条件が得られました。

## 31. 補充：商型から像への写像の値

先ほどの代表元によらない証明を使って quotientToRange を定義しました。

```lean
example {α β : Type*} (f : α → β) (a : α) : TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a := by
  rfl
```

商型上の写像が元の写像に対応することを確認しました。

## 32. 補充：商型から像への写像は単射

商写像の全射性で二つの商型の元を代表元で表し、同じ値を取れば同値であるという定義に戻ります。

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

同じ値を取る入力は既に商型で同一視されています。

## 33. 補充：商型から像への写像は全射

像の任意の元には、その値を与える入力が存在します。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  apply Subtype.ext
  exact ha
```

像のすべての元に到達します。

## 34. 総仕上げ：商集合と像の間の全単射

同値関係・商型・写像・像・単射と全射を組み合わせる補充演習です。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.quotientToRangeInjective f
  exact TextII.quotientToRangeSurjective f
```

商集合と像の自然な全単射を得ました。今後の同型定理につながります。
