# XPSGo [![PkgGoDev](https://pkg.go.dev/badge/github.com/xiaoqidun/xpsgo)](https://pkg.go.dev/github.com/xiaoqidun/xpsgo)
首个原生、全平台、纯 Go 语言高性能 XPS 引擎

# 实施标准
- 文档标准：XPS 1.0（.xps）、OpenXPS（.oxps）
- 图像格式：PNG、JPEG、TIFF、JPEG XR（.wdp、.jxr）
- 字体格式：TrueType（.ttf、.ttc）、CFF1（.otf）、混淆字体（.odttf）

# 安装指南
```shell
go get -u github.com/xiaoqidun/xpsgo
```

# 应用案例
[OFDGo](https://github.com/xiaoqidun/ofdgo)：使用 XPSGo 将 XPS 转换为可编辑的 OFD

# 创建文档
```go
package main

import (
	"context"
	"log"
	"os"

	"github.com/xiaoqidun/xpsgo"
)

func main() {
	ctx := context.Background()
	pkg, err := xpsgo.NewPackage(xpsgo.FormatXPS, nil)
	if err != nil {
		log.Fatal(err)
	}
	font, err := os.ReadFile("font.ttf")
	if err != nil {
		log.Fatal(err)
	}
	fontURI, err := pkg.AddFont(font)
	if err != nil {
		log.Fatal(err)
	}
	page := xpsgo.NewPage(794, 1123, "zh-CN")
	page.AddText(fontURI, xpsgo.Point{X: 76, Y: 100}, 24, "你好，XPSGo！", nil)
	if _, err := pkg.AddPage(ctx, page); err != nil {
		log.Fatal(err)
	}
	if err := pkg.WriteFile(ctx, "test.xps", nil); err != nil {
		log.Fatal(err)
	}
}
```

# 渲染全部
```go
package main

import (
	"context"
	"fmt"
	"image/png"
	"log"
	"os"

	"github.com/xiaoqidun/xpsgo"
)

func main() {
	ctx := context.Background()
	reader, err := xpsgo.Open(ctx, "test.xps", nil)
	if err != nil {
		log.Fatal(err)
	}
	defer reader.Close()
	for i := range reader.PageCount() {
		img, err := reader.Render(ctx, i, nil)
		if err != nil {
			log.Fatal(err)
		}
		out, err := os.Create(fmt.Sprintf("test_%d.png", i))
		if err != nil {
			log.Fatal(err)
		}
		if err := png.Encode(out, img); err != nil {
			out.Close()
			log.Fatal(err)
		}
		if err := out.Close(); err != nil {
			log.Fatal(err)
		}
	}
}
```

# 授权协议
本项目基于 [Apache License 2.0](https://github.com/xiaoqidun/xpsgo/blob/main/LICENSE) 协议开源，版权与署名声明详见 [NOTICE](https://github.com/xiaoqidun/xpsgo/blob/main/NOTICE) 文件