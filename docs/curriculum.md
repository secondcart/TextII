# TextII の学習ルート

[教材トップ](../README.md)

## 最初の9回

第1〜5回では、命題の形を見て、仮定を受け取るか、証人を選ぶか、場合を分けるかを判断します。第6〜9回では同じ手順を集合に移します。`x ∈ A ∩ B` を連言、`x ∈ ⋃ i, A i` を存在命題として読み直せたら、次の回へ進む準備ができています。

## 目的で選ぶ

| 学びたいこと | 通る回 | 途中で自分に問いかけること |
|---|---|---|
| Cantor の定理 | 第1〜9回、10・11と13・14の両方、16〜18、21 | どの元に対しても、対角集合とその像の違いを一つ指定できるか。 |
| 二値列と実数の非可算性 | 第18回までの共通経路、19、20 | 列挙に漏れがあることから、どうすれば実数全体の大きさについて結論できるか。 |
| 順序と像 | 第9回から10・12と13・14の両方、15 | 二つの像に共通の元があれば、その原像も同じだと言えるか。 |
| 公理から自然数を作る | 第21回、22、23、25 | 条件で集合を作るとき、どこで範囲を限定したか。帰納法を支える最小性は何か。 |
| 選択と Zorn の補題 | 第19回、24 | 明示的に一つ選べる場合と、存在だけを使う場合を説明できるか。 |
| 数の構成 | 第15・20・25回の後に26 | 代表元を取り替えても値は変わらないか。 |
| 構造と同型 | 第12・19回の後に27 | 全単射があれば加法や順序も必ず保存されるか。 |
| 基本演習（総合復習） | 第26・27回の後に28 | 目標から必要な定理を選べるか。 |
| 発展演習（可算性と濃度） | 第20回から29へ | 二つの実数を一つの実数で区別するにはどの単射をつなげるか。 |

第21回の前提は計455問です。第12・15・19・20回はその前に終える必要がありません。第24回と第29回は独立した終点です。第20回から、そのまま第29回で可算性と濃度を掘り下げられます。第28回は数の構成と同型も含むので、第26・27回が前提です。

## 各回と前提

地図の丸と回名が重なって読みにくい場合は、下の表を使ってください。**回番号**を選ぶと公開ゲームのその回の導入が開きます。「直前の前提回」をすべて終えた回を選びましょう。**テーマ**を選ぶと各問の導入、ゴール、折りたたみ式の解答と振り返りが読めます。先に紙に方針を一行だけ書き、詰まったらゲームの入力例を試してください。

| 回（ゲーム） | テーマ（解説） | 問題数 | 直前の前提回 | 学習目標 |
|--:|:--|--:|:--|:--|
| [1](https://adam.math.hhu.de/g/secondcart/textii/propositions) | [命題と真理値](world01.md) | 16 | なし | 真偽を問える式と、変数を代入して命題を作る式を区別する |
| [2](https://adam.math.hhu.de/g/secondcart/textii/connectives) | [否定・連言・選言](world02.md) | 16 | 1 | 否定・連言・選言を組み立て、仮定から必要な情報を取り出す |
| [3](https://adam.math.hhu.de/g/secondcart/textii/implications) | [含意と同値](world03.md) | 17 | 2 | 逆・裏・対偶・否定を区別し、必要条件と十分条件を使い分ける |
| [4](https://adam.math.hhu.de/g/secondcart/textii/quantifiers) | [量化記号](world04.md) | 25 | 3 | 量化の順序から証人の選び方を判断し、否定文を日本語で説明する |
| [5](https://adam.math.hhu.de/g/secondcart/textii/inference) | [恒真式と推論](world05.md) | 21 | 4 | 推論の妥当性を証明と反例で調べ、場合分けの根拠を説明する |
| [6](https://adam.math.hhu.de/g/secondcart/textii/sets) | [集合と要素](world06.md) | 24 | 5 | 所属・包含・集合の等号を論理式に直す |
| [7](https://adam.math.hhu.de/g/secondcart/textii/setoperations) | [集合演算](world07.md) | 20 | 6 | 和集合や共通部分の等式を元ごとの推論で証明する |
| [8](https://adam.math.hhu.de/g/secondcart/textii/setfamilies) | [集合族と添字](world08.md) | 27 | 7 | 添字付きの和と共通部分を存在と全称で読み分ける |
| [9](https://adam.math.hhu.de/g/secondcart/textii/powersetsproducts) | [冪集合と直積](world09.md) | 29 | 8 | 部分集合を一つの元として扱い、順序対から直積を調べる |
| [10](https://adam.math.hhu.de/g/secondcart/textii/relations) | [二項関係](world10.md) | 29 | 9 | 反射性・対称性・反対称性・推移性を例で判定する |
| [11](https://adam.math.hhu.de/g/secondcart/textii/equivalencerelations) | [同値関係と商集合](world11.md) | 33 | 10 | 同値類の一致を証明し、分割と商集合の関係を説明する |
| [12](https://adam.math.hhu.de/g/secondcart/textii/orderrelations) | [順序関係](world12.md) | 41 | 10 | 最大元と極大元、上界と上限を区別する |
| [13](https://adam.math.hhu.de/g/secondcart/textii/maps) | [写像](world13.md) | 34 | 9 | 定義域・終域を指定し、関数の等号や合成を示す |
| [14](https://adam.math.hhu.de/g/secondcart/textii/bijections) | [単射・全射・全単射](world14.md) | 32 | 13 | 単射・全射と逆写像の関係を証明する |
| [15](https://adam.math.hhu.de/g/secondcart/textii/imagespreimages) | [像と逆像](world15.md) | 38 | 12・14 | 集合演算と像・逆像の関係を調べ、等号の条件を見つける |
| [16](https://adam.math.hhu.de/g/secondcart/textii/compositionquotients) | [写像の合成と商集合](world16.md) | 34 | 11・14 | 合成の性質を確かめ、代表元によらない写像を商上に作る |
| [17](https://adam.math.hhu.de/g/secondcart/textii/finiteinfinite) | [有限集合と無限集合](world17.md) | 45 | 16 | 元の数の一意性を帰納法で証明し、無限集合と比較する |
| [18](https://adam.math.hhu.de/g/secondcart/textii/cardinalitybijections) | [濃度と全単射](world18.md) | 53 | 17 | 両向きの単射から全単射を作る Schröder–Bernstein の定理を証明する |
| [19](https://adam.math.hhu.de/g/secondcart/textii/countablesets) | [可算集合](world19.md) | 56 | 18 | 整数・自然数の組・有理数に番号を付ける |
| [20](https://adam.math.hhu.de/g/secondcart/textii/uncountablesets) | [非可算集合](world20.md) | 44 | 19 | 対角線論法と三進級数による単射から実数の非可算性を導く |
| [21](https://adam.math.hhu.de/g/secondcart/textii/cantortheorem) | [Cantorの定理](world21.md) | 33 | 18 | 対角集合を作り、冪集合の濃度が真に大きいことを示す |
| [22](https://adam.math.hhu.de/g/secondcart/textii/naivesettheory) | [素朴な集合論の限界](world22.md) | 27 | 21 | Russell の逆理と、集合形成の範囲を限る意味を説明する |
| [23](https://adam.math.hhu.de/g/secondcart/textii/zfcaxioms) | [ZFCの公理を眺める](world23.md) | 35 | 22 | 集合論の公理を仮定として明示し、どの結論に必要かを調べる |
| [24](https://adam.math.hhu.de/g/secondcart/textii/choiceaxiom) | [選択公理](world24.md) | 42 | 19 | 選択関数を作り、鎖の上界から極大元の存在を導く |
| [25](https://adam.math.hhu.de/g/secondcart/textii/naturalconstruction) | [自然数を集合から作る](world25.md) | 44 | 23 | 最小の帰納的集合から数学的帰納法を導く |
| [26](https://adam.math.hhu.de/g/secondcart/textii/numberconstruction) | [整数・有理数・実数の構成](world26.md) | 66 | 15・20・25 | 代表元の取り替えを検証し、Cauchy 列と切断で実数を考える |
| [27](https://adam.math.hhu.de/g/secondcart/textii/structureisomorphisms) | [構造として数学を見る](world27.md) | 39 | 12・19 | 同じ濃度の集合で、加法や順序まで保存できるかを調べる |
| [28](https://adam.math.hhu.de/g/secondcart/textii/basicexercises) | [基本演習](world28.md) | 39 | 26・27 | 集合・写像・可算性・数の構成・同型の証明方法を選び直す |
| [29](https://adam.math.hhu.de/g/secondcart/textii/advancedexercises) | [発展演習：可算性と濃度](world29.md) | 37 | 20 | 商型から像への全単射や実数平面と実数直線の等濃性を証明する |

## 授業で扱うときに

- 第11回では、同値類への所属を `TextII.mem_eqClass` で関係に戻します。最後の列挙では、同じブロックに属する二点の選び方を先に手で数えましょう。
- 第17回の要素数の一意性では、`revert m` で変数を戻し `apply TextII.natInduction` で基底と帰納段階に分けます。通常の帰納法の例は [第20回の補充教材](../Test/World20Supplement.lean) でも比較できます。
- 第20回では三進展開の桁を 0 と 2 に限った三進級数を使います。[級数の評価の補足](series.md) は発展資料です。非可算性の証明では、どの区間に入るかと、どの入力から来たかを考えます。
- 第21回は第18回から直接進めます。まず[第8問の図](world21-diagonal.svg)で、行番号と同じ列に注目する理由を確認します。第20回を学んだ場合は第28問で二値列と比較し、第33問では[復号写像を使わない直接証明](../Test/World21Supplement.lean)と公理への依存を比べられます。
- [第22回](world22.md) では、第21回の対角線論法を使い、自己所属を調べます。第21問の[所属の比較図](world22-membership.svg)で `R ⊆ A` と `R ∉ A` を読み分けたら、第26問で普遍集合の存在と分出の関係を確かめます。
- [第23回](world23.md) は、抽象的な所属関係にどの公理を仮定したかと、型付き集合で直接使える定理とを比べます。第23問の[後者の図](world23-successor.svg)は、ここから進める[第25回](world25.md)につながります。第35問から選び方をさらに調べる場合は、第19回から分岐する[第24回](world24.md)も参照してください。
- [第24回](world24.md) には[第19回](world19.md)から進めます。第12問で有限選択と可算選択の違いを考え、第22問で整数の番号付けを使って整列順序を作ります。第32問で最小元が一意に決まる条件を調べ、第42問では[三元集合の真部分集合の図](world24-maximal.svg)を使い、有限の場合と一般の極大イデアルの存在証明を比べます。
- [第25回](world25.md) は[第23回](world23.md)の後者を使います。第7問で所属と包含を比べ、第20問で[出発点と ω の関係](world25-omega.svg)を調べます。第24問は ω の帰納法を導く問題です。第38問では自然数の順序を使って後者の単射性を示し、第44問では Lean の自然数の帰納法で二つの加法を比較します。
- [第26回](world26.md) では、自然数の組から整数を、分母が 0 でない整数の組から有理数を作ります。第8問の[格子点の図](world26-lattice.svg)や第25問の反例で、同値関係を確かめましょう。第44・63問では、数列の極限と切断の境界を有理数の範囲で調べます。第26回と第27回を終えると第28回に進めます。
- [第27回](world27.md) では、第8問で三つの全単射を比べ、第16問の[ハッセ図](world27-orders.svg)で順序の保存と反映を読み分けます。第30問では整数全体から偶数全体への加法同型を分類し、第35問では第19回の稠密性を使って順序同型の有無を調べます。
- [第28回](world28.md) では、第11問で単射と全射の判定を、第20問で正の自然数への番号付けを復習します。第29問では[符号の木](world28-binary-code.svg)を逆にたどり、[補足教材](../Test/World28Supplement.lean)で復号が必ず止まる理由を強い帰納法で確かめます。
- [第29回](world29.md) では、第20回までの道具を使います。第5問で直積の形を、第23問で有限部分集合の番号付けを調べます。第31問で作る比較列を[第37問の図](world29-plane.svg)で追い、平面と直線の濃度が等しい理由を確かめましょう。[補足教材](../Test/World29Supplement.lean) で紙の課題の計算を検証できます。
