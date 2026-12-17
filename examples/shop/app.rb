# frozen_string_literal: true

require_relative "out/shop"

order = Shop.parse_order(7, "ann", "A1 x 3, R2")
order = order.with(discount: Shop::Discount::Percent.new(p: 10))
puts Shop.receipt(order)
p Shop.by_category(order).sort.to_h
p Shop.category_report(order)
p Shop.top_lines(order, 1)
p Shop.tag_index(Shop.catalog)

["Z9", "A1 x lots", "R2 x 100", "box"].each do |text|
  Shop.parse_order(8, "bob", text)
rescue Shop::Lydite::Error => e
  p e.value
end

apple = Shop::Product.new(sku: "A1", name: "Apple", price: 120, category: :food)
p Shop::Order.new(id: 9, customer: "cy", lines: [Shop::Line.new(product: apple)])

more = Shop.parse_order(8, "bob", "R2, B3 x 2, A1")
merged = Shop.order_merge(order, more)
p merged.lines.map { |l| [l.product.sku, l.qty] }
p [Shop::Discount::Flat.new(amount: 500), Shop::Discount::BuyNGetOne.new(n: 2)].map { |d| Shop.order_total(merged.with(discount: d)) }
p Shop.stats([order, more, merged])
p Shop.stats([])
p [Shop.compare_orders(order, more), Shop.compare_orders(more, more)]
p [Shop.cheapest_in(:food)&.name, Shop.cheapest_in(:toy)&.name]
p [Shop.slug("  Hello, World!  "), Shop.slug("Café")]
p [Shop.price_histogram, Shop.price_histogram(2000)]
p Shop.number_lines(%w[a b c])
p Shop.order_total(Shop.sample)
